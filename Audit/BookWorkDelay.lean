import Audit.BookWorkActor
import Audit.MutualDelayConsistency

namespace Obligations.Audit.BookWork
open Consistency Composition Delay
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

def sample (blocked : Bool) : Assessment Bool Unit := ⟨blocked,⟨3,0⟩,⟨3,0⟩,()⟩

/-- В реестровом примере вторая единица покрыта при полном препятствии.
Проецируем только вывод об отказе по этой единице в день 2. -/
def reference (blocked allowed : Bool) :=
  ∃ r, Witness MutualDelayConsistency.model (sample blocked) r ∧
    MutualDelayConsistency.model.derives (sample blocked) () () (.refusal ⟨1,2⟩ 2 allowed) ∧
    allowed = decide (r.1 ≤ 1)

theorem reference_exact (blocked allowed : Bool) :
    reference blocked allowed ↔ allowed = !blocked := by
  obtain ⟨r,w⟩ := MutualDelayConsistency.delay_realizable (sample blocked) ⟨rfl,rfl⟩
  have proof : MutualDelayConsistency.model.derives (sample blocked) () ()
      (.refusal ⟨1,2⟩ 2 (!blocked)) :=
    ⟨Or.inr ⟨rfl,rfl⟩,(MutualDelayConsistency.period_balance blocked).2.1⟩
  have yes : (!blocked) = decide (r.1 ≤ 1) := by
    simpa [MutualDelayConsistency.model] using w.2 () () _ proof
  constructor
  · rintro ⟨z,other,_,same⟩
    have eq : z = r := other.1.trans w.1.symm
    rw [eq] at same
    exact same.trans yes.symm
  · rintro rfl
    exact ⟨r,w,proof,yes⟩

variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (contract : String) (h : BookElection.Hearing file)
variable (blocked : Bool)
def beforeHearing : Moment := ⟨h.day,0⟩

def obstacle : Barrier String P :=
  let yes := evidence file true
  {ref := ref file contract,id := "отказ в приёмке",actor := file.seller,receivesAs := .creditor,
   part := ⟨0,1⟩, starts := moment file 3,established := yes,
   ends := some (beforeHearing file h,.decided true (beforeHearing file h)),
   ground := .refusedTender yes yes,otherwiseAble := yes,preventsPerformance := yes}

def calendar : Delay.Case String P :=
  let s := (duty file contract).case.schedule
  let paid := match h.performance with
    | .pending => []
    | .fulfilled e => [Delay.Entry.mk ⟨e.day,24⟩ 1]
  {schedule := {s with paid := paid,completeThrough := beforeHearing file h},
   barriers := if blocked then [obstacle file contract h] else []}

def atPoint (t : Moment) :=
  (calendar file contract h blocked).position ⟨0,1⟩ t (beforeHearing file h)

/-- Гипотетическое заявление для проверки наличия права. В книгу не вносится. -/
def mayRefuse (t : Moment) :=
  (calendar file contract h blocked).refusal ⟨0,1⟩ t
    ⟨⟨contract,file.work⟩,file.seller,file.buyer,t,.decided true t,.decided true t⟩
    t (beforeHearing file h)

def expected (barrier : Bool) : Position :=
  let n := if barrier then 1 else 0
  ⟨1,1,⟨n,n⟩,⟨n,n⟩,⟨1-n,1-n⟩⟩

theorem read_refusal (t : Moment) (b : Bool) (date : (beforeHearing file h).before t = false)
    (position : atPoint file contract h blocked t = .ok (expected b)) :
    mayRefuse file contract h blocked t = .ok (!b) := by
  let c := calendar file contract h blocked
  have same : c.schedule.ref = ref file contract := rfl
  have empty : c.ends = [] := rfl
  have now : t.before t = false := by simp [Moment.before]
  change ({c with ends := []} : Delay.Case String P).position ⟨0,1⟩ t (beforeHearing file h) = _ at position
  unfold mayRefuse
  generalize eq : calendar file contract h blocked = k
  change c = k at eq
  subst k
  have yes : (Damages.PerformanceAfterLiability.Refusal.mk ⟨contract,file.work⟩ file.seller file.buyer
      t (.decided true t) (.decided true t)).proven (beforeHearing file h) = .ok true := by
    let e := ClaimTransfer.Statutory.Evidence.decided true t
    let seen := beforeHearing file h
    let check := fun issue : Damages.PerformanceAfterLiability.Issue String =>
      (e.atTime seen).elim (Except.error issue) Except.ok
    simp [Damages.PerformanceAfterLiability.Refusal.proven,ClaimTransfer.Statutory.Evidence.atTime,
      now,date,bind,Except.bind,pure,Except.pure]
    change ((check .receiptOfNotice).bind fun _ =>
        (check .lossOfInterest).bind fun _ => Except.ok true) = .ok true
    simp [Except.bind,check,e,seen,ClaimTransfer.Statutory.Evidence.atTime,date]
  simp [Case.refusal,same,ref,date,now,empty,position,Except.mapError,bind,Except.bind,pure,Except.pure,yes]
  cases b <;> rfl

def delayFacts :=
  file.requested < h.day ∧
  (BookElection.hearing file h).obligation.DueAndOutstanding h.day ∧
  atPoint file contract h blocked (moment file 2) = .ok (expected false) ∧
  atPoint file contract h blocked (moment file 3) = .ok (expected blocked) ∧
  atPoint file contract h blocked (beforeHearing file h) = .ok (expected false)

def delayLaw (allowed : Bool) :=
  delayFacts file contract h blocked ∧
  mayRefuse file contract h blocked (moment file 3) = .ok allowed ∧
  mayRefuse file contract h blocked (beforeHearing file h) = .ok true ∧
  reference blocked allowed ∧
  (expected blocked).debtorDelay.certain + (expected blocked).creditorDefault.certain = 1 ∧
  (allowed = true ↔ (expected blocked).debtorDelay.exact = some 1)

theorem delay_exact (allowed : Bool) :
    delayLaw file contract h blocked allowed ↔
    delayFacts file contract h blocked ∧ allowed = !blocked := by
  constructor
  · intro w
    exact ⟨w.1,(reference_exact _ _).mp w.2.2.2.1⟩
  · rintro ⟨facts,rfl⟩
    have later := facts.1
    have during := read_refusal file contract h blocked (moment file 3) blocked
      (by simp [moment,beforeHearing,Moment.before]; omega) facts.2.2.2.1
    have after := read_refusal file contract h blocked (beforeHearing file h) false
      (by simp [Moment.before]) facts.2.2.2.2
    refine ⟨facts,during,after,(reference_exact _ _).mpr rfl,?_⟩
    cases blocked <;> decide

end Obligations.Audit.BookWork
