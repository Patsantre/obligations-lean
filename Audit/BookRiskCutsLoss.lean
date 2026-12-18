import Audit.BookRiskCutsFile
namespace Obligations.Audit.BookRiskCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts BookPriceCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable (law early pass : Bool)

theorem amounts :
    quote law early pass 1 12 4 3 = .ok (0,0) ∧
    quote law early pass 2 12 4 3 = .ok (5,5) := by
  cases law <;> cases early <;> cases pass <;> constructor <;> rfl

theorem reject :
    quote false false false 2 12 4 3 .allForSingleRight = .error .allocation ∧
    quote false false false 2 12 4 3 (.attributed 6) = .error .allocation ∧
    quote false false false 2 12 4 6 = .error .allocation ∧
    quote false false false 2 12 10 3 = .error .loss := by
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

def justified (a b r net : Nat) :=
  (∃ left, (costs a b r).allocateRefund (some (.money 7)) 5 = .ok left) ∧
  (costs a b r).increment = net ∧ net ≤ a-b

theorem costRule (a b r net : Nat) :
    justified a b r net ↔ r ≤ 5 ∧ net+r = a-b := by
  have limit := Warranty.lossLimitedToAdditionalCost (costs a b r)
  change (costs a b r).increment ≤ a-b at limit
  unfold justified
  constructor
  · rintro ⟨⟨left,h⟩,e,_⟩
    rw [Warranty.Loss.allocateRefund_exact] at h
    simp [costs,Warranty.Loss.increment] at h e
    omega
  · rintro ⟨h,e⟩
    have same : (costs a b r).increment = net := by
      simp [costs,Warranty.Loss.increment]
      omega
    refine ⟨⟨5-r,?_⟩,same,same ▸ limit⟩
    rw [Warranty.Loss.allocateRefund_exact]
    simp [costs]
    omega

end Obligations.Audit.BookRiskCuts
