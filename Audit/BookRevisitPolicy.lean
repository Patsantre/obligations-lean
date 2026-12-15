import Audit.BookRevisitJoint
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

inductive Outcome where
  | unchanged | reassigned | protectedConflict | infeasible
  deriving DecidableEq, Repr

def diagnose : Outcome :=
  if conflicts ls new ps = [] then .unchanged
  else if check ls new lock ps then .reassigned
  else if review ls new then .protectedConflict else .infeasible

theorem diagnoses (h : refines old new) (ok : Legal ls old ps) :
    (diagnose ls new lock ps = .unchanged ↔ Legal ls new ps) ∧
    (diagnose ls new lock ps = .reassigned ↔ ¬ Legal ls new ps ∧ possible ls new lock ps) ∧
    (diagnose ls new lock ps = .protectedConflict ↔
      ¬ possible ls new lock ps ∧ ∃ q, Legal ls new q) ∧
    (diagnose ls new lock ps = .infeasible ↔ ¬ ∃ q, Legal ls new q) := by
  have a := clear_iff ls old new ps h ok
  have b := check_iff ls old new lock ps h ok
  have c := review_iff ls new
  have one : Legal ls new ps → possible ls new lock ps := fun law =>
    ⟨ps,law,fun _ _ => rfl⟩
  have two : possible ls new lock ps → ∃ q, Legal ls new q := by
    rintro ⟨q,law,_⟩
    exact ⟨q,law⟩
  unfold diagnose
  split
  · rename_i y
    have r := a.mp y
    have p := one r
    have o := two p
    simp [r,p,o]
  rename_i y
  have r := mt a.mpr y
  split
  · rename_i yes
    have p := b.mp yes
    have o := two p
    simp [r,p,o]
  rename_i no
  have p := mt b.mpr no
  split <;> rename_i k
  · simp [r,p,c.mp k]
  simp [r,p,←c,k]

theorem fewer (other : K → Bool) (le : ∀ i, other i = true → lock i = true)
    (ok : possible ls new lock ps) : possible ls new other ps := by
  obtain ⟨qs,law,same⟩ := ok
  exact ⟨qs,law,fun i h => same i (le i h)⟩

end Obligations.Audit.BookRevisit
