import Audit.BookPriceCutsShared
namespace Obligations.Audit.BookPriceCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law early pass : Bool) (n m x y d z : Nat)

local notation "At" => BookPriceCuts.shared part objected intact yes seq law

theorem examples105 :
    At true false 7 5 2 0 0 1 ∧ ¬ At true false 7 5 2 0 0 0 ∧
    At false false 7 5 2 0 1 0 ∧ At false false 7 5 2 0 1 1 ∧
    At true true 7 5 2 0 0 0 ∧ At false true 7 5 2 0 0 0 ∧
    At false true 5 7 0 2 0 0 ∧ ¬ At false true 5 7 1 3 0 0 := by
  simp only [← BookPriceCuts.decision105]
  decide

theorem before105 :
    At early false n m x y d z ↔
      (n + y = m + x ∧ (x = 0 ∨ y = 0)) ∧
        ((early = true ∧ d = 0 ∧ z = 1) ∨ (early = false ∧ d = 1 ∧ z ≤ 1)) := by
  rw [← BookPriceCuts.decision105,BookPriceCuts.accept,decide_eq_true_eq]
  cases early <;> simp [debt,eq_comm]

theorem after105 :
    At early true n m x y d z ↔
      (n + y = m + x ∧ (x = 0 ∨ y = 0)) ∧ d = 0 ∧ z = 0 := by
  rw [← BookPriceCuts.decision105,BookPriceCuts.accept,decide_eq_true_eq]
  cases early <;> simp [debt,eq_comm]

theorem inverse105 (a : At early pass n m x y d z) (k : Nat) (l e p : Bool)
    (b : BookPriceCuts.shared part objected intact yes seq l e p n k x y d z) :
    m = k ∧ pass = p ∧ (pass = false → early = e) := by
  rw [← BookPriceCuts.decision105,BookPriceCuts.accept,decide_eq_true_eq] at a b
  cases early <;> cases pass <;> cases e <;> cases p <;>
    simp [debt] at * <;> omega

theorem boundary105 :
    (BookPriceCuts.accept early pass n m x y d z = true ↔ At early pass n m x y d z) ∧
    (At early pass n m x y d z → ∀ k l e p,
      BookPriceCuts.shared part objected intact yes seq l e p n k x y d z →
        m = k ∧ pass = p ∧ (pass = false → early = e)) ∧
    (calendar n m = .ok (.waitingForPrice,.ok none) ↔ m < n) ∧
    statement {(chainOf law early true) with base :=
      {prior law early true with payments := rows early true ++ [sent]}} =
        statement (chainOf law early true) ∧
    statement {(chainOf law early true) with base :=
      {prior law early true with payments := rows early true ++ [{sent with id := 903,time := ⟨50,4⟩}]}} =
        .error .unsupportedRemittance := by
  exact ⟨BookPriceCuts.decision105 ..,inverse105 part objected intact yes seq law early pass n m x y d z,
    (distinct n m).2,twice law early⟩

end Obligations.Audit.BookPriceCuts
