import Audit.BookWorkDelay
import Audit.CompensatedPerformanceConsistency
import Audit.ReplacementWorkConsistency

namespace Obligations.Audit.BookWork
open Consistency Composition Damages PerformanceAfterLiability
open AtDebtorExpense (Replacement)
variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (contract : String) (h : BookElection.Hearing file)
variable (i : Incident file)

def breach : Breach String P :=
  ⟨(result file contract i).claim,.episode (liability file contract i)⟩

/-- Отдельная квалификация нарушения как ненадлежащего исполнения.
Оценка на момент слушания, до выбора иных средств защиты. -/
def matter : Matter String P BookElection.Act :=
  let fault := breach file contract i
  let facts := (episode file i fault.ref).history
  {contract := contract,principalDuty := file.work,performance := BookElection.hearing file h,
   breach := fault,failure := .improper,understood := evidence file true,coversPerformance := .pending,
   file := {facts.file with completeThrough := beforeHearing file h},
   sanction := {ref := fault.ref,currency := "RUB",incident := facts.incident,throughDay := h.day}}

def caseAt : Assessment (Matter String P BookElection.Act) Unit :=
  ⟨matter file contract h i,beforeHearing file h,beforeHearing file h,()⟩

def keeps :=
  ∃ offers, Witness (CompensatedPerformanceConsistency.model String P BookElection.Act)
    (caseAt file contract h i) (.retained,offers) ∧
    ∀ p, offers (file.seller,file.buyer,p) ↔
      p = (BookElection.pair file).substitute ∧ (BookElection.hearing file h).BasisForCoercion

theorem retained (later : file.requested < h.day) (same : (result file contract i).claim = ref file contract) :
    keeps file contract h i := by
  have valid : (CompensatedPerformanceConsistency.model String P BookElection.Act).admissible
      (caseAt file contract h i) := by
    refine ⟨?_,?_,rfl,⟨rfl,?_,?_,?_⟩,?_,rfl,rfl,rfl,rfl,?_,?_⟩
    all_goals simp [caseAt,matter,episode,breach,same,ref,beforeHearing,moment,
      evidence,ClaimTransfer.Statutory.Evidence.atTime,Surety.Moment.before,
      BookElection.hearing,BookElection.original,ChoiceSettlement.AlternativeDuty.fixedDuty] <;> try omega
  obtain ⟨⟨status,offers⟩,w⟩ := CompensatedPerformanceConsistency.performance_realizable _ valid
  have eq : status = Status.retained := w.1.1
  subst status
  refine ⟨offers,w,?_⟩
  intro p
  have hq := w.1.2 (file.seller,file.buyer,p)
  simpa [caseAt,matter,PerformanceInKind.Case.MayDemandInKind,Obligation.MatchesClaim,
    BookElection.hearing,BookElection.original,ChoiceSettlement.AlternativeDuty.fixedDuty] using hq

structure Quote (file : BookElection.File P) where
  provider : P
  independent : provider ≠ file.seller ∧ provider ≠ file.buyer
  fee : Nat
  ceiling : Nat
  saving : Nat
  within : saving ≤ file.amount
  incurred : Bool

variable (q : Quote file)
def order : Replacement String P :=
  ⟨breach file contract i,⟨file.work,"место исполнения","RUB",1,file.amount,.buy⟩,
    q.provider,"заказ","расход",beforeHearing file h,1,q.fee,q.ceiling,q.saving,q.incurred⟩

def expense := if q.incurred then min q.ceiling q.fee - q.saving else 0

def replacement (amount : Nat) :=
  let x := order file contract h i q
  ∃ pos, Witness (ReplacementWorkConsistency.model String P)
    ⟨x,x.ordered,x.ordered,()⟩ pos ∧ pos.available = 0 ∧ pos.additionalCost = amount ∧
    ∀ n, x.book.mayArrange x.breach x.lot (fun _ => .ok x.lot.units) (x.proposal n) x.ordered x.ordered =
      .ok false

theorem cost_exact (later : file.requested < h.day)
    (same : (result file contract i).claim = ref file contract)
    (liable : liability file contract i = .liable) (amount : Nat) :
    replacement file contract h i q amount ↔ amount = expense file q := by
  let x := order file contract h i q
  have valid : x.supported := by
    refine ⟨rfl,?_,?_,?_,Nat.zero_lt_one,?_,?_,?_⟩
    all_goals simp [x,order,breach,same,ref,moment,beforeHearing,Surety.Moment.before,
      q.independent.1,q.independent.2,q.within,Breach.liability,liable] <;> try omega
  have clock : x.ordered.before x.ordered = false := by simp [Surety.Moment.before]
  constructor
  · rintro ⟨pos,w,_,eq,_⟩
    have samePos := w.1.1
    rw [← eq,samePos]
    change x.feeDue - x.saving = _
    cases inc : q.incurred <;> simp [x,order,Replacement.feeDue,expense,inc]
  · rintro rfl
    obtain ⟨pos,w⟩ := ReplacementWorkConsistency.work_realizable
      ⟨x,x.ordered,x.ordered,()⟩ ⟨valid,rfl,clock⟩
    refine ⟨pos,w,?_,?_,?_⟩
    · rw [w.1.1]; rfl
    · rw [w.1.1]
      change x.feeDue - x.saving = _
      cases inc : q.incurred <;> simp [x,order,Replacement.feeDue,expense,inc]
    · intro n
      rw [x.canArrange _ clock valid]
      change Except.ok (decide (0 < n ∧ n+1 ≤ 1)) = _
      simp
      omega

end Obligations.Audit.BookWork
