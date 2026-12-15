import Audit.BookAssetCutsShared
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (first : Bool) (old next due excess : Nat)

local notation "At" => BookAssetCuts.shared part objected intact yes seq

theorem examples105 :
    At true 10 5 45 0 ∧ ¬ At false 10 5 45 0 ∧ At false 10 5 0 0 ∧
    At true 40 20 0 0 ∧ At false 40 20 0 0 ∧ At true 40 30 0 10 ∧
    ¬ At false 40 30 0 10 ∧ ¬ At true 40 20 1 1 := by
  simp only [← decision105]
  decide

theorem incompatible (a b : Asset Nat) (basis : Basis) (n d m : Nat)
    (h : b ≠ a ∨ ¬ BookAsset.compatible b basis) :
    (transfer a b basis n d m).fund.held = n ∧
    (lookup (transfer a b basis n d m) 4).map DebtAccount.remaining = some d := by
  have zero : credit a b basis n d m = 0 := by
    apply Classical.byContradiction
    intro bad
    have e := (qualifies a b basis n d m).mp (Nat.pos_of_ne_zero bad)
    exact h.elim (fun v => v e.1) (fun v => v e.2.1)
  have q := ledger a b basis n d m
  dsimp only at q
  rw [zero] at q
  exact ⟨q.1,q.2.2⟩

theorem boundary105 (n d m : Nat) :
    (matchesFee first old next due excess = true ↔ At first old next due excess) ∧
    ((At true old next due excess ∧ At false old next due excess) ↔
      old+next = 60 ∧ due = 0 ∧ excess = 0) ∧
    (At true old next due excess →
      ((due = (vector (BookCosts.net details) old next).1 ∧
       (due,excess) ≠ vector (BookCosts.net details) old next) ↔ 60 ≤ old+next)) ∧
    (transfer (.shares 7) (.money 7) .loss n d m).fund.held = n ∧
    BookReserve.report (stock 1) 4 = .inr (0,2,8,some 0) ∧
    BookReserve.report (stock 2) 4 = .inr (0,10,0,some 8) ∧
    guardAt (stock 1) ⟨2,1⟩ shares = .error .stale ∧
    guardAt (stock 2) ⟨2,1⟩ shares = .ok 8 ∧
    guardAt simultaneous ⟨47,1⟩ buy = .error .collision ∧
    stockFee 2 = some (.error .specialLaw) ∧
    costs (exampleFile true .ordinary) false false false = .ok (.outsideParagraph,0,0,0) ∧
    costs (exampleFile true .ordinary) false true false = .ok (.plenum18,60,45,0) ∧
    costs (exampleFile true .otherInseparable) true false false = .ok (.outsideParagraph,0,0,0) := by
  exact ⟨decision105 ..,overlap105 ..,alternative105 part objected intact yes seq old next due excess,
    (incompatible (.shares 7) (.money 7) .loss n d m (Or.inl (by decide))).1,
    custody.1,custody.2.1,guarded.2.2.2.2.1,guarded.2.2.2.2.2.1,guarded.2.2.2.2.2.2,
    fees.2.2.2.2.2.2,fees.2.2.2.1,fees.2.2.2.2.1,noShift.2.2⟩

end Obligations.Audit.BookAssetCuts
