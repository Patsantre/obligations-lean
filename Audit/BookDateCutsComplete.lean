import Audit.BookDateCutsShared
namespace Obligations.Audit.BookDateCuts
open ClaimTransfer ClaimTransfer.Future ClaimTransfer.Formality
open BookAssetCuts BookPaperCuts BookAssentCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law : Bool) (k fixed known : Nat) (kind : EntryKind) (r : Nat)

local notation "At" => BookDateCuts.shared part objected intact yes seq law

theorem examples105 :
    At 3 2 6 .registered 9 ∧ ¬ At 3 2 6 .application 9 ∧
    ¬ At 3 2 6 .orderToRegister 9 ∧ ¬ At 3 2 6 .registered 8 ∧
    ¬ At 3 2 6 .registered 10 ∧ ¬ At 1 2 6 .registered 9 ∧
    ¬ At 3 3 6 .registered 9 ∧ ¬ At 3 2 7 .registered 9 := by
  simp only [← BookDateCuts.decision105]
  decide

theorem boundary105 (f : FileFacts Nat Nat) (a : Level) :
    (accept k fixed known kind r = true ↔ At k fixed known kind r) ∧
    (a.satisfies f.required = true ↔
      a.satisfies (f.originalForm.getD .oral) = true ∧ a.satisfies f.independentMinimum = true ∧
      a.satisfies f.agreedForConclusion = true) ∧
    marked 2 6 3 4 = .error .identityEvidence ∧
    holder normal law (tick 3) (tick 5) = .error (.inl .identityEvidence) ∧
    holder normal law (tick 3) (tick 6) = .error (.inr .formEvidence) ∧
    holder invalid law (tick 3) last = .ok (4,1,[1,0]) ∧
    holder (facts .application 9) law (tick 3) last = .ok (5,1,[1,1]) ∧
    third normal law (tick 2) .unresolved = .ok .noTransfer ∧
    third normal law (tick 8) .neitherKnewNorShouldKnow = .ok .protectedThirdParty ∧
    third normal law (tick 9) .unresolved = .ok .registered ∧
    third invalid law (tick 9) .unresolved = .ok .noTransfer ∧
    third (facts .application 9) law (tick 9) .unresolved = .ok .knowledgeEvidence := by
  have obs := observations law
  exact ⟨BookDateCuts.decision105 ..,form ..,delayed.1,obs.1,obs.2.1,
    obs.2.2.2.2.1,obs.2.2.2.2.2,publicity law⟩

end Obligations.Audit.BookDateCuts
