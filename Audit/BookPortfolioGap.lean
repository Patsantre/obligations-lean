import Audit.BookPortfolioOverlap
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def pendingAssessment : Assessment (Bool → Lawsuits String String) Profile :=
  ⟨pendingPair,endDate,⟨9,0⟩,sarbash⟩

theorem pending_gap :
    let m := Portfolio.combined pairPlan sameRemainder (fun h => h = pendingPair)
    m.admissible pendingAssessment ∧
    m.gap pendingAssessment ⟨false,⟨(paragraph Tag.suit,()),()⟩⟩ ∧
    ¬ m.gap pendingAssessment ⟨true,⟨(paragraph Tag.suit,()),()⟩⟩ ∧
    JointlyRealizable m := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,?_⟩,?_,overlap_control.2.2.2⟩
  · apply (uncertain endDate 8 500
      (summaryOf (receive cappedOut 5 partialSale) endDate 8 (pendingPair false))).mpr
    change 250 < 500
    decide
  intro gap
  have bad : 300 < 300 := (uncertain endDate 9 300
    (summaryOf (receive cappedOut 5 majorSale) endDate 9 (pendingPair true))).mp gap.2
  omega

end Obligations.Audit.BookFill.ChargeTests
