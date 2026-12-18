import Audit.BookRiskCutsShared
namespace Obligations.Audit.BookRiskCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts BookPriceCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law early pass defect : Bool) (d z refund net : Nat)

local notation "At" => BookRiskCuts.shared part objected intact yes seq law

theorem examples105 :
    At false false false 1 0 0 0 ∧ At false false false 1 1 0 0 ∧
    At false false true 1 0 5 5 ∧ At true false true 0 1 5 5 ∧
    At true true true 0 0 5 5 ∧ At false true false 0 0 0 0 ∧
    ¬ At false false false 1 0 5 5 ∧ ¬ At true true true 0 0 5 8 := by
  simp only [← BookRiskCuts.decision105]
  decide

theorem boundary105 (a b r x : Nat) :
    (At early pass defect d z refund net ↔
      (debt early pass = d ∧ low early pass ≤ z ∧ z ≤ high pass) ∧
      refund = (if defect then 5 else 0) ∧ net = refund) ∧
    (justified a b r x ↔ r ≤ 5 ∧ x+r = a-b) ∧
    (check law early pass 2).map (fun f => (f.1,f.2.length)) =
      (BookPointClaims.checkRight true 10000 20).map (fun f => (f.1,f.2.length)) ∧
    BookCessionRisk.quote d false = .ok (0,0) ∧
    BookCessionRisk.quote d true = .ok (7000,0) ∧
    BookCessionRisk.ask d 21 false none = .ok none ∧
    quote false false false 2 12 4 3 .allForSingleRight = .error .allocation ∧
    quote false false false 2 12 4 3 (.attributed 6) = .error .allocation ∧
    quote false false false 2 12 4 6 = .error .allocation ∧
    quote false false false 2 12 10 3 = .error .loss ∧
    risk (tick 7) (tick 8) = .ok (some ⟨grant,6,1,false,false⟩) ∧
    risk (tick 7) last = .ok (some ⟨grant,6,1,true,false⟩) ∧
    risk (tick 8) last = .ok (some ⟨grant,6,1,true,true⟩) := by
  have c := BookCessionRisk.separate d
  exact ⟨bounds105 ..,costRule ..,(BookRiskCuts.compare law early pass).2,c.1,c.2.1,c.2.2.1,
    reject.1,reject.2.1,reject.2.2.1,reject.2.2.2,risks⟩

end Obligations.Audit.BookRiskCuts
