import Audit.InstallmentTender
import Audit.PartialPerformanceConsistency

namespace Obligations.Audit.InstallmentPart
open PartialPerformance PaymentAllocation SplitTransferAccrual InstallmentTender

variable {K P I : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq P]

/-- Предложение относится к цене. Фактически предложенная часть цены задана
отдельно, поэтому её можно оценить и при отказе от зачисления. -/
def priceOffer (st : State s) (terms : Terms K) (day : Nat) (side : Side) (price : Nat) : PartialPerformance.Offer :=
  ⟨dueNow st terms day side,price⟩

abbrev Permission := Source → PartialPerformance.Offer → Bool

def rule (permits : Permission) : Rule311 := ⟨True,fun s o => permits s o = true⟩

private def sources : List Source := [.statute,.otherLegalAct,.terms,.custom,.nature]

private theorem listed (s : Source) : s ∈ sources := by
  cases s <;> simp [sources]

/-- Оценка одного возражения о неполноте без вывода по иным основаниям. -/
def refusal (permits : Permission) (o : PartialPerformance.Offer) : Bool :=
  decide (0 < o.offered ∧ o.offered < o.due) && !sources.any (fun s => permits s o)

theorem refusal_exact (p : Permission) (o : PartialPerformance.Offer) :
    refusal p o = true ↔ (rule p).MayRefuse o := by
  simp [refusal,rule,Rule311.MayRefuse,PartialPerformance.Offer.IsPart,List.any_eq_true]
  intro _ _
  rw [Bool.eq_false_iff]
  simp [List.any_eq_true,listed]

/-- При применимости статьи к обогащению и совпадении разрешающих оснований
квалификация отказа совпадает с зарегистрированным выводом для того же предложения. -/
theorem agrees_with_registered (a : Consistency.Assessment PartialPerformanceConsistency.History Unit)
    (clock : a.knownThrough.before a.cut = false) (p : Permission)
    (scope : a.history.enrichment.Applies311)
    (facts : ∀ s, a.history.enrichment.permits s a.history.offer ↔ p s a.history.offer = true) :
    ∃ o, Consistency.Composition.Witness PartialPerformanceConsistency.partialOffer a o ∧
      (o = .refusalAllowed ↔ refusal p a.history.offer = true) := by
  have ref : Paragraphs.Specializes PartialPerformanceConsistency.partialOffer
      (Paragraphs.entry ⟨.performance,4⟩).statement := .direct
  obtain ⟨o,w⟩ := ref.realizable (Paragraphs.entry ⟨.performance,4⟩).proved a clock
  refine ⟨o,w,?_⟩
  rw [refusal_exact]
  constructor
  · intro eq
    subst o
    obtain ⟨_,part,absent⟩ := w.1
    exact ⟨trivial,part,fun ⟨s,yes⟩ => absent s ((facts s).mpr yes)⟩
  · rintro ⟨_,part,absent⟩
    exact w.2 .mayRefuse () .mayRefuse
      ⟨rfl,scope,part,fun ⟨s,yes⟩ => absent ⟨s,(facts s).mp yes⟩⟩

structure PartEvidence where
  offeredPrice : Side → Nat
  permission : Side → Permission
  voluntary : Side → Bool

/-- Для проверяемой проводки предложение цены должно совпасть с фактическим
уменьшением цены. Правомерное добровольное принятие подтверждается отдельно. -/
def justified (st next : State s) (terms : Terms K) (day : Nat) (e : PartEvidence) (i : Side) :=
  let tender := priceOffer st terms day i (e.offeredPrice i)
  applied st next i = tender.offered ∧
    ((rule (e.permission i)).MayRefuse tender → e.voluntary i = true)

inductive Issue (K : Type) where
  | timingOrPosting (reason : InstallmentTender.Issue K)
  | differentPrice (i : Side)
  | incomplete (i : Side)



private def verify (st next : State s) (terms : Terms K) (day : Nat) (e : PartEvidence) (i : Side) :
    Except (Issue K) Unit := do
  let tender := priceOffer st terms day i (e.offeredPrice i)
  if applied st next i ≠ tender.offered then throw (.differentPrice i)
  if refusal (e.permission i) tender && !e.voluntary i then throw (.incomplete i)
  return ()

private theorem verify_exact (st next : State s) (terms : Terms K) (day : Nat) (e : PartEvidence) (i : Side) :
    verify st next terms day e i = .ok () ↔ justified st next terms day e i := by
  unfold justified verify
  simp only [← refusal_exact]
  split <;> simp_all [throw,MonadExceptOf.throw,bind,Except.bind,pure,Except.pure]

def check (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) (timing : Evidence)
    (part : PartEvidence) : Except (Issue K) (SplitTransferParagraphs.Outcome × State s) := do
  let (o,b) ← (InstallmentTender.check st terms t timing).mapError .timingOrPosting
  verify st b terms t.received.day part .first
  verify st b terms t.received.day part .second
  return (o,b)

theorem check_exact (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer)
    (timing : Evidence) (part : PartEvidence) (o b) :
    check st terms t timing part = .ok (o,b) ↔ post st terms t = .ok (o,b) ∧
      ∀ i, supported st b terms t.received.day timing i ∧ justified st b terms t.received.day part i := by
  have splitAll : (post st terms t = .ok (o,b) ∧ ∀ i, supported st b terms t.received.day timing i ∧
      justified st b terms t.received.day part i) ↔ InstallmentTender.check st terms t timing = .ok (o,b) ∧
      justified st b terms t.received.day part .first ∧ justified st b terms t.received.day part .second := by
    rw [InstallmentTender.check_exact]
    constructor
    · rintro ⟨p,h⟩
      exact ⟨⟨p,fun i => (h i).1⟩,(h .first).2,(h .second).2⟩
    · rintro ⟨⟨p,h⟩,f,g⟩
      exact ⟨p,fun i => ⟨h i,by cases i <;> assumption⟩⟩
  rw [splitAll]
  cases run : InstallmentTender.check st terms t timing with
  | error err => simp [check,run,Except.mapError,bind,Except.bind]
  | ok pair =>
    obtain ⟨v,z⟩ := pair
    constructor
    · intro ok
      cases one : verify st z terms t.received.day part .first <;>
        simp [check,run,one,Except.mapError,bind,Except.bind] at ok
      cases two : verify st z terms t.received.day part .second <;> simp [two,pure,Except.pure] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨rfl,(verify_exact ..).mp one,(verify_exact ..).mp two⟩
    · rintro ⟨eq,one,two⟩
      cases eq
      simp [check,run,(verify_exact ..).mpr one,(verify_exact ..).mpr two,Except.mapError,
        bind,Except.bind,pure,Except.pure]

private def sales : Sales Nat Nat Unit := ⟨1,2,⟨1,(),1,5,.unsecured⟩,⟨2,(),1,5,.unsecured⟩,by decide⟩
private def start : State sales := opening ⟨sales.opening,{costs := 10},{}⟩ ⟨5,0⟩
private def terms : Terms Nat where
  dueDay _ := 5
  episode _ := 1
  currency := 1
  district := 2
  rates := {depositsFrom := 1,keyFrom := 2,ruble := 1,year := fun _ => .common,
            deposits := fun _ _ _ => none,keyRate := fun _ => some 0}
  liable _ _ := .liable
  installments _ face := [⟨5,min face 50⟩,⟨8,face - min face 50⟩]
  covers := by intro i face; simp; omega

private def assess (cash price early : Nat) (custom accepted : Bool) :=
  let t : SplitTransferBook.Transfer :=
    ⟨⟨6,0⟩,⟨cash,3⟩,⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,.atPayment .first⟩⟩
  let e : Evidence := ⟨fun _ => 5,fun _ => .betweenBusinesses none,fun _ => early⟩
  let parts : PartEvidence := ⟨fun i => if i = .first then price else 0,
    fun _ src offer => match src with | .custom => custom && offer.offered == 20 | _ => false,
    fun _ => accepted⟩
  match check start terms t e parts with
  | .ok (_,b) => some (b.accounts.debt .first).principal
  | .error _ => none

#guard assess 30 20 0 false false == none
#guard assess 30 20 0 true false == some 80
#guard assess 30 20 0 false true == some 80
#guard assess 30 30 0 true true == none
#guard assess 60 50 0 false false == some 50
#guard assess 70 60 0 false true == none
#guard assess 70 60 10 false false == some 40

end Obligations.Audit.InstallmentPart
