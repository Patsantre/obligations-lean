import Audit.AssignmentRiskConsistency
import Audit.BookRiskCutsFile
namespace Obligations.Audit.BookRiskCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts BookPriceCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable (law early pass : Bool)

open AssignmentRiskConsistency Priority
def grant : Grant Nat Nat := ⟨92,5,tick 3,1⟩
def rival : Grant Nat Nat := ⟨93,6,tick 5,1⟩
def competition : AssignmentRiskConsistency.History Nat Nat Item :=
  ⟨101,4,⟨1,6,.money 7,1,false⟩,grant,[rival],
   [⟨101,92,4,.knew,tick 3,tick 9⟩,⟨101,92,6,.shouldHaveKnown,tick 8,tick 9⟩],last⟩

def risk (t u : Moment) :=
  (Order.mk (some grant) [rival]).paymentRisk 101 4 competition.payment t competition.facts last u

theorem risks :
    risk (tick 7) (tick 8) = .ok (some ⟨grant,6,1,false,false⟩) ∧
    risk (tick 7) last = .ok (some ⟨grant,6,1,true,false⟩) ∧
    risk (tick 8) last = .ok (some ⟨grant,6,1,true,true⟩) := by
  have h := payment_risk competition (tick 8) last (by
    refine ⟨by decide,⟨rival,by decide,rfl⟩,rfl,?_⟩
    change ∀ k ∈ competition.facts, _
    simp [competition,grant,tick,Moment.before])
  exact ⟨rfl,rfl,h⟩

end Obligations.Audit.BookRiskCuts
