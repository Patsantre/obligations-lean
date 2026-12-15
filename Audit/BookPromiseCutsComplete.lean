import Audit.BookPromiseCutsTrial
namespace Obligations.Audit.BookPromiseCuts
open BookPromise IndependentGuarantee
open Surety
open Surety.Deadline Surety.Change
open BookDischarge (jan feb dates succession_cases)
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => BookPromiseCuts.shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified BookDischargeCuts.regular 15

theorem examples105 :
    Sheet (indexed .other) 7 unknown 0 .surety 20 15 ∧
    Sheet (indexed .bank) 7 unknown 0 .independent 25 25 ∧
    ¬ Sheet (indexed .other) 7 unknown 0 .surety 20 20 ∧
    ¬ Sheet (paper .bank none) 7 unknown 0 .independent 0 0 := by
  simp only [← decision105]
  decide

theorem trial105 (d : Document Nat Nat) (x : Nat) (p : Path) (a b : Nat) :
    Sheet d 7 unknown x p a b ↔ trial d x = some (p,a,b) := by
  have base := (examples105 part objected intact yes seq).1.1
  constructor
  · intro h
    exact (compare105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified BookDischargeCuts.regular 15 d 7 unknown x p a b h).1
  intro h
  refine ⟨base,?_⟩
  apply (exactResult ..).mp
  exact h

theorem boundary105 (x : Nat) :
    Sheet (indexed .bank) 7 unknown x .independent (25-x) (25-x) ∧
    Sheet (indexed .other) 7 unknown x .surety (min 20 (25-x-2)) (min 15 (25-x-2)) ∧
    ((∃ n, Sheet (indexed .other) 7 unknown x .surety n n) ↔ 8 ≤ x) ∧
    (∀ p a b, Sheet (indexed .other) 7 unknown x p a b →
      Path.surety = p ∧ min 20 (25-x-2) = a ∧ min 15 (25-x-2) = b) ∧
    assess (.money "RUB") false = .ok (some ⟨"банк","фонд",.perform ⟨.money "RUB",400⟩⟩) ∧
    assess (.genericGoods "зерно") false = .error .performanceNeedsAdaptation ∧
    assess (.shares "А") true = .ok (some ⟨"банк","фонд",.perform ⟨.shares "А",400⟩⟩) ∧
    assess (.bonds "Б") true = .ok (some ⟨"банк","фонд",.perform ⟨.bonds "Б",400⟩⟩) := by
  have second := (trial105 part objected intact yes seq _ _ _ _ _).mpr (alternatives x).2
  refine ⟨(trial105 part objected intact yes seq _ _ _ _ _).mpr (alternatives x).1,
    second,?_,unique105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified BookDischargeCuts.regular 15 _ _ _ _ _ _ _ second,goods⟩
  simp only [trial105,threshold]

end Obligations.Audit.BookPromiseCuts
