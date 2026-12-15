import Audit.BookPauseCutsRoute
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

def audit :=
  match (paid n).principalPaid later with
  | .error _ => false
  | .ok amount =>
    decide (amount = n ∧ n ≤ 17) && (valid n xs && BookBeneficiary.check (origin xs)) &&
      decide (low n xs ≤ loss ∧ loss ≤ high n xs)

def shared :=
  BookReviewCuts.shared part objected intact yes seq (some 5) none 33 37 ∧
  path ∧ (paid n).principalPaid later = .ok n ∧ n ≤ 17 ∧ feasible n xs loss

local notation "At" => BookPauseCuts.shared part objected intact yes seq

theorem decision105 : audit n xs loss = true ↔ At n xs loss := by
  have h := (BookReviewCuts.examples105 part objected intact yes seq).1
  rw [shared,and_iff_right h,and_iff_right verified,range]
  unfold audit
  cases (paid n).principalPaid later with
  | error _ => simp
  | ok amount =>
    simp only [Except.ok.injEq,Bool.and_eq_true,decide_eq_true_eq,valid,List.all_eq_true]
    simp only [and_assoc]

theorem unique105 (receipt : (paid n).principalPaid later = .ok n) (cap : n ≤ 17) :
    (At n xs loss ∧ ∀ k, At n xs k → k = loss) ↔
    (valid n xs && BookBeneficiary.check (origin xs)) = true ∧
      low n xs = loss ∧ high n xs = loss := by
  have h := (BookReviewCuts.examples105 part objected intact yes seq).1
  simp only [shared,and_iff_right h,and_iff_right verified,and_iff_right receipt,and_iff_right cap]
  exact identified ..

theorem conserved105 (h : At n xs loss) :
    loss ≤ n ∧ ∃ f, BookBeneficiary.consistent n loss xs f ∧
      ∀ j ≤ n, (loss - f j) + f j = loss := by
  obtain ⟨_,_,_,_,_,f,ok⟩ := h
  have zero : f 0 = 0 := ok.2.1 ⟨0,0⟩ (by simp [BookBeneficiary.anchors])
  have full : f n = loss := ok.2.1 ⟨n,loss⟩ (by simp [BookBeneficiary.anchors])
  have e := ok.1 n 0
  refine ⟨by omega,f,ok,?_⟩
  intro j le
  have a := ok.1 j n
  omega

end Obligations.Audit.BookPauseCuts
