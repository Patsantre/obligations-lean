import Obligations.Consistency
import Obligations.UnilateralExercise

namespace Obligations.Audit.UnilateralConsistency
open UnilateralExercise Consistency

structure History (Party Act : Type) where
  agreement : Agreement Party Act
  notice : Notice agreement

inductive Reading where
  | sarbash | plenum54

inductive Finding where
  | effect (active : Bool)
  | fee (amount : Nat)

structure Outcome where
  effective : Bool
  incurred : Option Nat

variable {P A : Type}

/-- Случаи, в которых п. 15 постановления № 54 добавляет специальное
исключение. По с. 47 книги вывод о таком исключении оставляем открытым. -/
def exceptionApplies (h : History P A) : Bool :=
  h.notice.causedByOtherBreach || h.agreement.origin h.notice.act == some .mandatoryLaw

def assessedFee (h : History P A) (day : Nat) : Reading → Option Nat
  | .plenum54 => some (h.agreement.feeIncurred h.notice day)
  | .sarbash =>
    if h.agreement.inEffect h.notice day && h.agreement.business == .both &&
        (h.agreement.grant h.notice.act).agreedFee != 0 && exceptionApplies h
    then none else some (h.agreement.feeIncurred h.notice day)

def effectiveFacts (h : History P A) (day : Nat) : Prop :=
  ∃ origin received, h.agreement.origin h.notice.act = some origin ∧
    h.notice.delivery.day = some received ∧ h.notice.exerciseOtherwiseProper = true ∧
    received + (h.agreement.grant h.notice.act).noticeDays ≤ day

theorem effect_iff (h : History P A) (day : Nat) :
    h.agreement.inEffect h.notice day = true ↔ effectiveFacts h day := by
  cases o : h.agreement.origin h.notice.act <;> cases d : h.notice.delivery.day <;>
    cases p : h.notice.exerciseOtherwiseProper <;>
    simp [effectiveFacts, Agreement.inEffect, Agreement.effectiveDay, o,d,p]

theorem exceptionalFeeByReading (h : History P A) (day : Nat)
    (active : h.agreement.inEffect h.notice day = true) (business : h.agreement.business = .both)
    (positive : 0 < (h.agreement.grant h.notice.act).agreedFee)
    (excluded : h.agreement.origin h.notice.act = some .mandatoryLaw ∨ h.notice.causedByOtherBreach = true) :
    assessedFee h day .sarbash = none ∧ assessedFee h day .plenum54 = some 0 := by
  have special : exceptionApplies h = true := by
    rcases excluded with law | breach <;> simp [exceptionApplies, *]
  exact ⟨by simp [assessedFee, active, business, Nat.ne_of_gt positive, special],
    congrArg some (mandatoryOrBreachNoFee _ _ _ excluded)⟩

inductive Question where
  | exercise | payment

def exerciseModel : Model (History P A) Reading Unit Question Finding Outcome where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    (o.effective = true ↔ effectiveFacts a.history a.cut.day) ∧
    (o.effective = false → o.incurred = some 0) ∧
    (o.incurred = none ↔ a.reading = .sarbash ∧ o.effective = true ∧
      a.history.agreement.business = .both ∧
      (a.history.agreement.grant a.history.notice.act).agreedFee ≠ 0 ∧ exceptionApplies a.history = true) ∧
    (∀ n, o.incurred = some n → 0 < n →
      o.effective = true ∧ a.history.agreement.business = .both ∧
      n = (a.history.agreement.grant a.history.notice.act).agreedFee)
  derives a _ q f := match q, f with
    | .exercise, .effect b => b = a.history.agreement.inEffect a.history.notice a.cut.day
    | .payment, .fee n => assessedFee a.history a.cut.day a.reading = some n
    | _, _ => False
  satisfies o q f := match q, f with
    | .exercise, .effect b => b = o.effective
    | .payment, .fee n => o.incurred = some n
    | _, _ => False
  gap a q := match q with
    | .exercise => False
    | .payment => assessedFee a.history a.cut.day a.reading = none

theorem exercise_realizable : JointlyRealizable (exerciseModel (P := P) (A := A)) := by
  intro a _
  let h := a.history
  let day := a.cut.day
  let active := h.agreement.inEffect h.notice day
  let fee := assessedFee h day a.reading
  refine ⟨⟨active,fee⟩, ⟨effect_iff _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro inactive
    change h.agreement.inEffect h.notice day = false at inactive
    cases read : a.reading <;> simp [fee, read, assessedFee, Agreement.feeIncurred, inactive]
  · change assessedFee h day a.reading = none ↔ _
    cases a.reading <;> simp [assessedFee, active, h, day, and_assoc]
  · intro n incurred positive
    change assessedFee h day a.reading = some n at incurred
    have base : h.agreement.feeIncurred h.notice day = n := by
      cases read : a.reading <;> simp [read, assessedFee] at incurred
      · split at incurred <;> simp_all
      · exact incurred
    unfold Agreement.feeIncurred at base
    split at base
    · rename_i cond
      simp only [Bool.and_eq_true, beq_iff_eq] at cond
      exact ⟨cond.1.1.1,cond.1.1.2,base.symm⟩
    · omega
  · intro _ q f proof
    cases q <;> cases f <;> exact proof

theorem exercise_compatible : Compatible (exerciseModel (P := P) (A := A)) :=
  joint_implies_compatible _ exercise_realizable

end Obligations.Audit.UnilateralConsistency
