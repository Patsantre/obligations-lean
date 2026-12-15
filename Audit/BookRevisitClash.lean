import Audit.BookRevisitRelease
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def safeB := retain noneHeld 1
def safeC := retain noneHeld 2
def safeBoth := retain safeB 2

theorem together :
    possible sample (record 6) safeB initial ∧
    possible sample (record 6) safeC initial ∧
    ¬ possible sample (record 6) safeBoth initial := by
  have test := fun l => check_iff sample start (record 6) l initial (onset ..) initial_ok
  rw [←test,←test,←test]
  decide

theorem mandatory :
    established sample (record 6) noneHeld initial (fun _ => True)
      (fun q => extract 0 initial ≠ extract 0 q) ∧
    ¬ established sample (record 6) noneHeld initial (fun _ => True)
      (fun q => extract 1 initial ≠ extract 1 q) ∧
    ¬ established sample (record 6) noneHeld initial (fun _ => True)
      (fun q => extract 2 initial ≠ extract 2 q) := by
  have test := must_iff sample start (record 6) noneHeld initial (onset ..) initial_ok
  rw [←test,←test,←test]
  decide

theorem no_unique :
    ¬ established sample (record 6) noneHeld initial (fun _ => True) (fun p => secondShare p = 0) ∧
    ¬ established sample (record 6) noneHeld initial (fun _ => True) (fun p => secondShare p ≠ 0) := by
  obtain ⟨p,q,l,r,a,b⟩ := alternatives
  constructor
  · intro h
    have := h.2 q ⟨r,by simp [preserves,noneHeld],trivial⟩
    omega
  intro h
  exact h.2 p ⟨l,by simp [preserves,noneHeld],trivial⟩ a

end Obligations.Audit.BookRevisit
