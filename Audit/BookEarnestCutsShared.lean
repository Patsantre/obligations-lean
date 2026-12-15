import Audit.BookEarnestCutsPosted
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (original first : Bool) (x y : Nat)

def history :=
  kind source ⟨43,1⟩ = .ok .advance ∧ kind source ⟨44,1⟩ = .ok .earnest ∧
  settle source .ordinary none = .ok (some (0,50,0,.ok 30)) ∧
  settle source BookDouble.half none = .ok (some (25,25,0,.error .offsetBasis)) ∧
  afterReturns = .ok (17,12,some ⟨1,2,.perform ⟨.money 7,5⟩⟩) ∧
  (∀ c r, (posted first 30 6).interestThrough 48 c r = .ok ⟨0,0⟩) ∧
  settle source BookDouble.half (some (if original then .deposit else .awardedSanction)) =
    .ok (some (25,25,0,.ok (damage original))) ∧
  halfResult 50 80 25 original = .ok (25 + damage original) ∧
  (∀ r, leftOver (40-r) 5 (damage original) true = leftOver (40-r) 5 (damage original) false ↔
    commutes (40-r) (damage original) 5)

theorem checked : history original first := by
  refine ⟨audit.1,audit.2.1,ordinary,byCause.2.2.2,reconciled.1,postedTrace first,
    ?_,?_,fun r => agree 40 5 (damage original) r⟩
  · cases original
    · exact byCause.2.2.1
    · exact byCause.2.1
  · cases original
    · exact (totals 50 80 25).2
    · exact (totals 50 80 25).1

def shared :=
  BookCloseCuts.shared part objected intact yes seq 6 3 20 ⟨2,4,1⟩ ∧
  history original first ∧ admissible original first x y

local notation "At" => BookEarnestCuts.shared part objected intact yes seq

theorem decision105 :
    test original first x y = true ↔ At original first x y := by
  rw [shared,and_iff_right (BookCloseCuts.examples105 part objected intact yes seq).1,
    and_iff_right (checked ..),proved]

theorem ambiguous105 :
    ((∃ b, At true b x y) ∧ (∃ b, At false b x y)) ↔
      ((x = 5 ∧ 15 ≤ y ∧ y ≤ 30) ∨ (x = 0 ∧ 20 ≤ y ∧ y ≤ 30)) := by
  simp only [← decision105,proved,bothReadings]

end Obligations.Audit.BookEarnestCuts
