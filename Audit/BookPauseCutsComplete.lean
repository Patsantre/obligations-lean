import Audit.BookPauseCutsShared
namespace Obligations.Audit.BookPauseCuts
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open BookReviewCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
open BookBeneficiary (Point)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (n : Nat) (xs : List Point) (loss : Nat)
local notation "At" => BookPauseCuts.shared part objected intact yes seq

def records : List Point := [⟨5,2⟩,⟨12,6⟩]
def conflict : List Point := [⟨8,3⟩,⟨10,6⟩]

theorem examples105 :
    At 17 records 6 ∧ At 17 records 11 ∧ ¬ At 17 records 12 ∧
    At 17 [⟨8,3⟩] 8 ∧ At 17 [⟨10,6⟩] 8 ∧ ¬ At 17 conflict 8 ∧
    ¬ At 9 records 6 ∧ ¬ At 18 records 8 ∧ At 0 [] 0 ∧ ¬ At 0 [] 1 := by
  simp only [← decision105]
  decide

theorem losses105 : At 17 records loss ↔ 6 ≤ loss ∧ loss ≤ 11 := by
  have base := (examples105 part objected intact yes seq).1
  have good := ((range ..).mp base.2.2.2.2).1
  rw [shared,and_iff_right base.1,and_iff_right verified,and_iff_right counted.2.1,
    and_iff_right (show 17 ≤ 17 from Nat.le_refl _),range,and_iff_right good]
  rfl

theorem oldAndNew :
    (cost hold 3 (some true) 4).map List.length =
      (BookPause.damagesFor BookPause.good "фонд" (some true)).map List.length ∧
    (cost (proceeding now (some false) 7) 3 (some true) 4).map List.length =
      (BookPause.damagesFor BookPause.bad "фонд" (some true)).map List.length ∧
    (cost (proceeding now none 7) 3 (some true) 4).map List.length =
      (BookPause.damagesFor BookPause.dubious "фонд" (some true)).map List.length := by
  obtain ⟨a,b,_,_,c⟩ := BookPause.damages_test
  rw [a,b,c,costs.1,costs.2.1,costs.2.2.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem boundary105 :
    (At 17 records loss ↔ 6 ≤ loss ∧ loss ≤ 11) ∧
    (At 17 records loss → loss ≤ 17) ∧
    (At 17 (⟨17,8⟩ :: records) 8 ∧ ∀ k, At 17 (⟨17,8⟩ :: records) k → k = 8) ∧
    result (paid 17) hold later = .ok (some (.ordinary .noBalance)) ∧
    result (paid 18) hold later = .ok (some (.ordinary .noBalance)) ∧
    holdNotices normal tooEarly now = .ok [duty 3 ⟨30,6⟩,duty 1 ⟨30,6⟩] ∧
    checked normal tooEarly now = .error .beforeReceipt ∧
    notices late (answer 3 37) later = .ok [served 37] ∧
    result late hold now = .ok (some (.refuse [.expired])) ∧
    (cost (proceeding now none 7) 3 (some true) 4).map List.length =
      (BookPause.damagesFor BookPause.dubious "фонд" (some true)).map List.length := by
  exact ⟨losses105 part objected intact yes seq loss,
    fun h => (conserved105 part objected intact yes seq 17 records loss h).1,
    (unique105 part objected intact yes seq 17 _ 8 counted.2.1 (Nat.le_refl _)).mpr (by decide),
    balances.2.2.2.2.1,balances.2.2.2.2.2,early.1,early.2.2.1,delivery.1,delivery.2.2.2,
    oldAndNew.2.2⟩

end Obligations.Audit.BookPauseCuts
