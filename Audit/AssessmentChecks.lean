import Audit.PostingStatement

namespace Obligations.Audit.AssessmentChecks
open AssignedSetoff PostingReady
open Surety (Moment)
open Discharge (Book Duty)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

set_option maxHeartbeats 1500000 in
theorem compatible (c : ClaimTransfer.Denominated P I) (b : Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (cut : Moment)
    (delivery : n.delivered = some cut) (reading : Reading) (awareness) (scope : EarlyScope)
    (r : Result P) (run : assessOn c b basis n reading awareness scope = .ok (some r)) :
    AssessmentReady.compatible c b basis n := by
  have clear : priceCollision b c.price.target = false := by
    cases e : priceCollision b c.price.target
    · rfl
    rw [rejectCollision _ _ _ _ _ _ _ cut delivery e] at run
    contradiction
  rw [assessAt_eq _ _ _ _ _ _ _ cut delivery] at run
  unfold assessAt at run
  simp only [] at run
  split at run
  · contradiction
  rename_i h
  unfold AssessmentReady.compatible
  rw [clear]
  cases eq : c.price.subject <;> simp [eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨x,y⟩,z⟩,t⟩,v⟩,_⟩,_⟩,_⟩ := h
  exact ⟨x,y,z,t,v⟩

end Obligations.Audit.AssessmentChecks
