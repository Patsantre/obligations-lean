import Obligations.Novation
import Obligations.Consistency

namespace Obligations.Audit.NovationConsentConsistency
open Novation Consistency
open Surety (Moment)

private def approvals [DecidableEq P] (a : Deed P) (s : Novation.Security P) (asOf : Moment) :=
  (a.consents.filter (fun v => v.instrument == s.id && v.oldDebt == s.forDebt &&
    v.newDebt == a.replacement.target && v.provider == s.provider && !a.signed.before v.effective)).map
    (fun v => v.expresslyAgreed.atTime asOf)

theorem third_party [DecidableEq P] (a : Deed P) (s : Novation.Security P) (asOf : Moment)
    (third : s.provider ≠ a.debtor) :
    a.continues s asOf =
      (if !s.retainedByParties then .ok false
       else if some true ∈ approvals a s asOf then .ok true
       else if none ∈ approvals a s asOf then .error (.factNeeded s.id) else .ok false) := by
  unfold Deed.continues
  simp only [(beq_eq_false_iff_ne _ _).mpr third, Bool.false_eq_true,if_false]
  cases s.retainedByParties <;>
    by_cases grant : some true ∈ approvals a s asOf <;> by_cases pending : none ∈ approvals a s asOf <;>
    unfold approvals at * <;> simp only [Discharge.anyOf,grant,pending,if_true,if_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true] <;> rfl

theorem consent_witness [DecidableEq P] (a : Deed P) (s : Novation.Security P) (asOf : Moment) :
    some true ∈ approvals a s asOf ↔ ∃ v ∈ a.consents, v.instrument = s.id ∧
      v.oldDebt = s.forDebt ∧ v.newDebt = a.replacement.target ∧ v.provider = s.provider ∧
      a.signed.before v.effective = false ∧ v.expresslyAgreed.atTime asOf = some true := by
  simp [approvals,List.mem_map,List.mem_filter,and_assoc]

private def decision [DecidableEq P] (a : Deed P) (s : Novation.Security P) (asOf : Moment) :
    Except (Damages.Issue String) Bool :=
  if !s.retainedByParties then .ok false else if some true ∈ approvals a s asOf then .ok true
  else if none ∈ approvals a s asOf then .error (.factNeeded s.id) else .ok false

def model (P : Type) [DecidableEq P] :
    Model (Deed P) Unit Unit (Novation.Security P) (Except (Damages.Issue String) Bool)
      (Novation.Security P → Except (Damages.Issue String) Bool) where
  admissible _ := True
  possible a o := ∀ s, s.provider ≠ a.history.debtor → o s = decision a.history s a.knownThrough
  derives a _ s v := s.provider ≠ a.history.debtor ∧ v = a.history.continues s a.knownThrough
  satisfies o s v := v = o s
  gap _ _ := False

theorem consent_realizable [DecidableEq P] : JointlyRealizable (model P) := by
  intro a _
  refine ⟨fun s => decision a.history s a.knownThrough,fun _ _ => rfl,?_⟩
  intro _ s v h
  exact h.2.trans (third_party _ _ _ h.1)

end Obligations.Audit.NovationConsentConsistency
