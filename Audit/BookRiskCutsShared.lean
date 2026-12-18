import Audit.BookRiskCutsReview
import Audit.BookRiskCutsLoss
import Audit.BookRiskCutsRival
namespace Obligations.Audit.BookRiskCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts BookPriceCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law early pass defect : Bool) (d z refund net : Nat)

def shared (i j k h : Bool) (s : Sequence) (l e p bad : Bool) (b t back loss : Nat) :=
  BookPriceCuts.shared i j k h s l e p 7 5 2 0 b t ∧
  report l e p = .ok (b,if p then 1 else 0,low e p,high p,if p then 1 else 0) ∧
  BookRemit.Feasible .all [lot e p] t ∧
  demand l e p (if bad then 2 else 1) last =
    .ok (if b = 1 then some ⟨4,5,.perform 1⟩ else none) ∧
  quote l e p (if bad then 2 else 1) 12 4 3 = .ok (back,loss) ∧
  (bad = true → justified 12 4 3 loss)

def accept (e p bad : Bool) (b t back loss : Nat) :=
  BookPriceCuts.accept e p 7 5 2 0 b t &&
    decide (back = (if bad then 5 else 0) ∧ loss = back)

theorem decision105 :
    BookRiskCuts.accept early pass defect d z refund net = true ↔
      BookRiskCuts.shared part objected intact yes seq law early pass defect d z refund net := by
  rw [BookRiskCuts.accept,Bool.and_eq_true,decide_eq_true_eq,BookRiskCuts.shared,
    BookPriceCuts.decision105 part objected intact yes seq law]
  apply and_congr_right
  intro common
  have info := (BookPriceCuts.compute law early pass 7 5 2 0 d z).mp common.2.1
  have eq := info.2.1
  have valid := (rangeOf early pass z).mpr info.2.2
  have cash := settlement law early pass
  have claim := guarantee law early pass defect
  rw [eq] at cash claim
  rw [and_iff_right cash,and_iff_right valid,and_iff_right claim]
  have a := amounts law early pass
  cases defect <;> simp [a.1,a.2,costRule] <;> omega

theorem bounds105 :
    BookRiskCuts.shared part objected intact yes seq law early pass defect d z refund net ↔
      (debt early pass = d ∧ low early pass ≤ z ∧ z ≤ high pass) ∧
      refund = (if defect then 5 else 0) ∧ net = refund := by
  rw [← decision105,BookRiskCuts.accept,Bool.and_eq_true,decide_eq_true_eq,← reconcile,
      rangeOf,BookPriceCuts.accept,decide_eq_true_eq]
  simp

end Obligations.Audit.BookRiskCuts
