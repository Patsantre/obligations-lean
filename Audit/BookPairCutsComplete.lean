import Audit.BookPairCutsShared
namespace Obligations.Audit.BookPairCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Cession
open BookRevokeCuts BookAutonomyCuts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (r p a : Bool) (k : AssignmentClause) (u : Status)
local notation "At" => BookPairCuts.shared part objected intact yes seq

theorem examples105 :
    At false true true .withConsent .transferred ∧
    At false true false .withConsent .retained ∧
    At false true false .withoutConsent .transferred ∧
    At false false true .withoutConsent .retained ∧
    At false true true .prohibited .retained ∧
    At true true true .withConsent .priorReview := by
  simp only [← BookPairCuts.decision105]
  decide

theorem boundary105 :
    (At r p a k .transferred ↔ r = false ∧ pass p a k = true) ∧
    (∀ z, At r p a k z → state r p a k = z) ∧
    proofOfMove true true .withConsent ∧
    collect (dossier false true true .withConsent) 0 1 = paymentTo 3 ∧
    collect (dossier false true true .withConsent) 3 4 = paymentTo 3 ∧
    ask true .paper true 8 20 1 = paymentTo 0 ∧
    collect (dossier true true true .withConsent) 0 1 = blocked := by
  obtain ⟨first,_,_,_,_,last⟩ := BookPairCuts.examples105 part objected intact yes seq
  obtain ⟨_,_,proof,_,early,late⟩ := transfer105 part objected intact yes seq _ _ _ _ first
  have base := (BookPairCuts.decision105 part objected intact yes seq r p a k _).mp rfl
  exact ⟨by rw [← BookPairCuts.decision105]; cases r <;> cases e : pass p a k <;> simp [state,e],
    BookPairCuts.unique105 part objected intact yes seq _ _ _ _ _ base,proof,early,late,
    (earlier105 part objected intact yes seq _ _ _ _ last).2⟩

end Obligations.Audit.BookPairCuts
