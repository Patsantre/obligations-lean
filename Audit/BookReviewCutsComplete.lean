import Audit.BookReviewCutsShared
namespace Obligations.Audit.BookReviewCuts
open IndependentGuarantee IndependentGuarantee.Presentation IndependentGuarantee.Examination
open Surety (Moment)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (limit days : Option Nat) (x y : Nat)
local notation "F" => proper limit days
local notation "G" => terms limit days
local notation "At" => BookReviewCuts.shared part objected intact yes seq

theorem examples105 :
    At (some 5) none 33 37 ∧ At none (some 30) 33 62 ∧ At (some 6) (some 1) 33 33 ∧
    ¬ At (some 4) none 33 37 ∧ ¬ At none (some 31) 33 63 ∧ ¬ At none (some 0) 33 32 := by
  simp [calendar105,meets]

theorem objection :
    BookFiling.filing.inspect (BookFiling.policy .linked) BookFiling.cut =
      .ok (.defective (.missing "акт")) ∧
    feed shortAct = .ok (some (.defective (.missing 8),none)) := by
  have e := (BookFiling.unresolved_reason BookFiling.filing (BookFiling.policy .linked)
    BookFiling.cut (.missing "акт")).mp BookFiling.corrected
  exact ⟨e.2,samples.2.2.2.2.2⟩

theorem boundary105 :
    (At limit days x y ↔ meets limit ∧ 0 < days.getD 5 ∧ days.getD 5 ≤ 30 ∧
      x = 33 ∧ y = 32 + days.getD 5) ∧
    (At (some 5) none x y → x = 33 ∧ y = 37) ∧
    pay normal = .ok (some (.payOnRecognition claim)) ∧
    excluded.claimFiling 17 now = .ok (some claim) ∧
    feed excluded = .ok (some (.defective .ground,none)) ∧
    disputed.claimFiling 17 now = .ok (some claim) ∧
    feed disputed = .error .enclosuresUnproved ∧
    BookFiling.filing.inspect (BookFiling.policy .linked) BookFiling.cut =
      .ok (.defective (.missing "акт")) ∧
    feed shortAct = .ok (some (.defective (.missing 8),none)) ∧
    obligations forwarded = .ok [⟨.notify,⟨31,1⟩,some ⟨31,1⟩⟩,⟨.copyRequest,⟨31,1⟩,some ⟨31,1⟩⟩,
      ⟨.copyAnnex 1 0,⟨32,1⟩,some ⟨32,1⟩⟩] := by
  have a := (examples105 part objected intact yes seq).1
  exact ⟨calendar105 part objected intact yes seq limit days x y,
    fun h => unique105 part objected intact yes seq _ _ _ _ h _ _ a,
    choices.1,mismatch.1,samples.2.1,mismatch.2.2.1,samples.2.2.1,
    objection.1,objection.2,sequence.2⟩

end Obligations.Audit.BookReviewCuts
