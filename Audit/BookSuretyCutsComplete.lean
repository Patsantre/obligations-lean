import Audit.BookSuretyCutsShared
namespace Obligations.Audit.BookSuretyCuts
open Surety BookGuarantor
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def contract (citizen waived : Bool) (pay : Nat) : Bond Nat Nat :=
  ⟨{general with debtor := 1, creditor := 0, citizen := citizen, business := !citizen, scope := .specified 1},
   [⟨1,15,.penalty,pay,some 100⟩],{},⟨⟨20,1⟩,⟨16,2⟩,true,true,true,waived⟩⟩

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample

theorem examples105 :
    Sheet (contract true false 2) 16 ∧ Sheet (contract true true 2) 16 ∧
    Sheet (contract false false 2) 16 ∧ Sheet (contract false true 2) 21 ∧
    ¬ Sheet (contract false true 2) 16 ∧ ¬ Sheet (contract true true 4) 16 := by
  simp only [← decision105]
  decide

theorem boundary105 :
    Sheet (contract true true 2) 16 ∧ Sheet (contract false true 2) 21 ∧
    ¬ Sheet (contract false true 2) 16 ∧ ¬ Sheet (contract true true 4) 16 ∧
    ∃ m k, BookPenaltyCuts.exercise BookPenaltyCuts.sample 1 BookPenaltyCuts.scene m ∧
      BookPenaltyCuts.explains .contract BookPenaltyCuts.sample.hearing k ∧
      16 + (contract true true 2).loss.release true
        (exposure (contract true true 2) 1 1 0 15 20 3 k) =
        exposure (contract true true 2) 1 1 0 15 20 3 k := by
  obtain ⟨a₀,_,_,b,d,e⟩ := examples105 part objected intact yes seq
  have a : Sheet (contract true true 2) 16 := waiver105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample _ _ a₀ rfl true
  obtain ⟨m,k,f,g,_,h,_⟩ := release105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample _ _ a
  exact ⟨a,b,d,e,m,k,f,g,h⟩

end Obligations.Audit.BookSuretyCuts
