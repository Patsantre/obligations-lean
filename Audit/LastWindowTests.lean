import Audit.LastWindow
import Audit.ChainSlicesTests

namespace Obligations.Audit.LastWindowTests
open ClaimTransfer MixedPriceTests LastWindow ChainSlicesTests SingleBalanceTests
open Surety (Moment)
variable {P I : Type} [DecidableEq P]

def checkSchedule (price : Denominated P I) (cut : Moment) : Bool :=
  match price.chain.movesThrough cut with
  | .error _ => false
  | .ok ps =>
    match ps.getLast? with
    | none => false
    | some last =>
      match price.chain.movesThrough last.proposal.move.effective with
      | .error _ => false
      | .ok earlier => decide (earlier = ps)

theorem sound (price : Denominated P I) (cut : Moment) (h : checkSchedule price cut = true) :
    stable price cut := by
  intro ps ok last eq
  simp only [checkSchedule,ok,eq] at h
  split at h
  · contradiction
  simp_all

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem simultaneous : stable linked ⟨2,0⟩ := sound _ _ rfl
theorem resale : stable transferred ⟨4,0⟩ := sound _ _ rfl
theorem coincident : stable returned ⟨4,0⟩ := sound _ _ rfl
theorem noOrder : checkSchedule unlinked ⟨4,0⟩ = false := by rfl
theorem tooEarly : checkSchedule shuffled ⟨1,2⟩ = false := by rfl

end Obligations.Audit.LastWindowTests
