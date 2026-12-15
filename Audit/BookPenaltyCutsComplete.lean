import Audit.BookPenaltyCutsShared
namespace Obligations.Audit.BookPenaltyCuts
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def claim (rs : List Balance) : Case Nat :=
  ⟨⟨.oral,.document,true,true,true,[(1,4)],true,⟨0,1000,none⟩⟩,4,none,
    ⟨.contract,⟨0,1000,none⟩⟩,fun _ => .unknown,
    [⟨⟨10,none⟩,12,0⟩,⟨⟨13,none⟩,13,20000⟩],⟨10,none⟩,15,
    ⟨6,none,6,⟨false,false,true,false,false⟩,0,.bookGap,3,rs⟩⟩

def sample := claim [⟨0,3⟩,⟨2,1⟩]
def scene := delay sale BookExchangeCuts.full reversed 1 sample
def exempt := {sample with liability := fun _ => Penalty.liability .fault true false false}

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => BookPenaltyCuts.shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio

theorem examples105 :
    Sheet sample ∧ Sheet (claim [⟨0,4⟩]) ∧ Sheet (claim [⟨2,3⟩]) ∧
    ¬ Sheet (claim [⟨0,4⟩,⟨2,3⟩]) ∧ ¬ Sheet exempt := by
  simp only [← BookPenaltyCuts.decision105]
  decide

def reference : Case String :=
  ⟨raised.agreement,raised.event,raised.law,⟨raised.origin,raised.file.tariff⟩,
    raised.file.status,raised.file.entries,⟨1,none⟩,5,
    ⟨29,none,29,⟨false,false,false,false,false⟩,0,.bookGap,0,[]⟩⟩

def rental (r : Liability) :=
  (rent r).accrued none (some (term rate)) ⟨1,none⟩ 3

theorem contrast105 :
    consistent reference BookAccessory.base.id (invoiceDelay BookAccessory.base raised.file) ∧
    rental (Penalty.liability .fault true false false) =
      (delay sale BookExchangeCuts.full reversed 1 exempt).accrued none
        (some (clause sample.agreement 1 4)) sample.period sample.day ∧
    rental (Penalty.liability .businessDefault true false false) =
      .ok (some ⟨.contract,5 * sample.hearing.due⟩) := by
  refine ⟨(exactTest reference BookAccessory.base.id (invoiceDelay BookAccessory.base raised.file) rfl rfl).mp ?_,excuses.1,excuses.2.2⟩
  have h : sourceOK reference BookAccessory.base.id = true := raised_ok.1
  rw [test,h]
  decide

theorem boundary105 :
    Sheet sample ∧ ¬ Sheet (claim [⟨0,4⟩,⟨2,3⟩]) ∧
    consistent reference BookAccessory.base.id (invoiceDelay BookAccessory.base raised.file) ∧
    rental (Penalty.liability .fault true false false) = .ok (some ⟨.contract,0⟩) ∧
    (∀ k, (∃ m, exercise sample 1 scene m ∧ explains .contract sample.hearing k) ↔
      1 ≤ k ∧ k ≤ 3) ∧
    (∀ out, (∃ m k, exercise sample 1 scene m ∧ explains .contract sample.hearing k ∧
      max k 3 - 2 = out) ↔ out = 1) ∧
    (∀ k, pass sale (rules .proportional) (BookExchangeCuts.view BookExchangeCuts.full reversed 13)
      13 .provider k ↔ 0 < k ∧ k ≤ 20) := by
  obtain ⟨h,_,_,no,_⟩ := examples105 part objected intact yes seq
  refine ⟨h,no,contrast105.1,contrast105.2.1,range105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio sample h,?_,?_⟩
  · intro out
    refine (forecast105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio sample h 2 out).trans ?_
    change 1 ≤ out ∧ out ≤ 1 ↔ out = 1
    omega
  · exact base105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio sample h _ (List.mem_cons_self _ _) 13 (by decide) (by decide)

end Obligations.Audit.BookPenaltyCuts
