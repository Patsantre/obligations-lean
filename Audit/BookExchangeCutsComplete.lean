import Audit.BookExchangeCutsShared
namespace Obligations.Audit.BookExchangeCuts
open BookChoiceGroups PluralObligation BookPriorityClaim BookCreditorCuts
open BookDepositCuts ReciprocalPerformance BookSynallagma
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def afterSale (items : Journal) := items ++ [⟨.customer,3,20⟩]
def half := afterSale partialSale
def full := afterSale [⟨.provider,2,4⟩]
def empty := afterSale []
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale

theorem examples105 :
    Sheet half ∧ Sheet empty ∧ Sheet full ∧ ¬ Sheet partialSale ∧
    ¬ Sheet (half ++ [⟨.customer,11,1⟩]) ∧
    refused sale half reversed (rules .proportional) 4 15 10 ∧
    ceiling sale half reversed 4 15 = 0 ∧ ceiling sale half reversed 13 15 = 20 ∧
    buyer sale half reversed 12 = 2 ∧ buyer sale half reversed 13 = 0 := by
  simp only [← decision105,refused]
  exact ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl⟩

def slice (items : Journal) := view items reversed 2

theorem contrast105 :
    (Sheet empty ∧ suit sale (rules .proportional) (slice empty) .provider 40 2 =
      .ok .ownPerformanceMissing) ∧
    (Sheet full ∧ pass sale (rules .proportional) (slice full) 2 .provider 40) ∧
    Sheet half ∧
    protection sale (rules .proportional) (slice half) .customer .suspend none 2 = .ok ⟨20,.unnecessary⟩ ∧
    protection sale (rules .untilFull) (slice half) .customer .suspend none 2 = .ok ⟨40,.unnecessary⟩ ∧
    protection sale (rules (.restricted 5)) (slice half) .customer .suspend none 2 = .ok ⟨5,.unnecessary⟩ ∧
    protection sale (rules .excluded) (slice half) .customer .suspend none 2 = .ok ⟨0,.unnecessary⟩ := by
  obtain ⟨a,b,c,_⟩ := examples105 part objected intact yes seq
  exact ⟨⟨b,prepayment.1⟩,⟨c,prepayment.2.1⟩,a,scope_test⟩

theorem boundary105 :
    (Sheet empty ∧ suit sale (rules .proportional) (slice empty) .provider 40 2 =
      .ok .ownPerformanceMissing) ∧
    (Sheet full ∧ pass sale (rules .proportional) (slice full) 2 .provider 40) ∧
    (compatibleCut sale (view half reversed 15) 15 10 ∧ ¬ fits sale half reversed 4 15 10) ∧
    compatible sale half reversed 13 15 20 ∧
    (∀ u, whole sale half reversed 13 15 u ↔ 0 < u ∧ u ≤ 2) ∧
    remaining sale (view half reversed 12) .customer 12 = 0 ∧
    remaining sale (view half reversed 13) .customer 13 = 20 := by
  obtain ⟨a,b,h,_⟩ := contrast105 part objected intact yes seq
  refine ⟨a,b,?_,?_,?_,?_,?_⟩
  · exact (risk105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale half h 4 15 10 (by decide) (by decide) (by decide)).mpr (by decide)
  · exact ((refusal105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale half 13 15 20 (by decide) (by decide) (by decide)).mp (by decide)).2
  · exact (h.2.2.2.2 13 15 (by decide) (by decide) (by decide)).2.1
  · exact (h.2.2.1 12 (by decide) (by decide)).trans (by decide)
  exact (h.2.2.1 13 (by decide) (by decide)).trans (by decide)

end Obligations.Audit.BookExchangeCuts
