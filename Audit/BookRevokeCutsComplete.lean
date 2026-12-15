import Audit.BookRevokeCutsShared
namespace Obligations.Audit.BookRevokeCuts
open IndependentGuarantee IndependentGuarantee.Variation
open BookAutonomyCuts BookPromiseCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Base" => BookAutonomyCuts.shared part objected intact yes seq [entry 20 12] [entry 20 11]
local notation "At" => BookRevokeCuts.shared part objected intact yes seq

theorem examples105 :
    At 8 true .paper true .before .preserved ∧
    At 8 true .paper true .same .collision ∧
    At 8 true .paper true .after .withdrawn ∧
    At 8 true .paper false .before .withdrawn ∧
    At 8 false .paper false .after .preserved ∧
    At 8 true .oral false .after .preserved ∧
    ¬ At 7 true .paper true .before .preserved := by
  simp only [← BookRevokeCuts.decision105]
  decide

theorem boundary105 (x : Nat) (s : Slot) (o : Outcome) :
    (At x true .paper true s o ↔
      x = 8 ∧ ((s = .before ∧ o = .preserved) ∨ (s = .same ∧ o = .collision) ∨
        (s = .after ∧ o = .withdrawn))) ∧
    gap .paper true ∧
    (∀ y z, At y true .paper true .before z → 8 = y ∧ Outcome.preserved = z) ∧
    ask true .paper true 8 20 1 = .ok (obligation price 17) ∧
    ask true .paper true 8 20 2 = .error .collision ∧
    ask true .paper true 8 20 3 = .ok none := by
  obtain ⟨b,c,d,_⟩ := BookRevokeCuts.examples105 part objected intact yes seq
  have g := (timing105 part objected intact yes seq _ _ _ b).2.2.2
  refine ⟨?_,g,BookRevokeCuts.unique105 part objected intact yes seq _ _ _ _ _ _ b,
    b.2.2.2,c.2.2.2,d.2.2.2⟩
  cases s <;> cases o <;> simp [← BookRevokeCuts.decision105,outcome]

end Obligations.Audit.BookRevokeCuts
