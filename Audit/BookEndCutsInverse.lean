import Audit.BookEndCutsShared
namespace Obligations.Audit.BookEndCuts
open Discharge BookPaper
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence)
variable (left paid x y cut : Nat) (reg divisible : Bool)

local notation "At" => shared part objected intact yes seq

theorem inverse105 (h : At left paid x y cut reg divisible) :
    ∃ r, r ≤ 100 ∧ residual papers r = left ∧
      BookSecondary.remainder 550 200 150 (r+25) = left ∧
      ∀ j, j ≤ 100 → residual papers j = left → j = r := by
  obtain ⟨r,hr,eq⟩ := h.2.1
  change r ≤ 100 at hr
  change 225 + min r 100 = left at eq
  refine ⟨r,hr,eq,?_,?_⟩
  · unfold BookSecondary.remainder
    omega
  · intro j hj ej
    change 225 + min j 100 = left at ej
    omega

theorem examples105 :
    At 225 200 8 10 10 true true ∧ At 325 200 8 10 10 true true ∧
    ¬ At 224 200 8 10 10 true true ∧ ¬ At 326 200 8 10 10 true true ∧
    ¬ At 275 200 8 10 9 true true ∧ At 275 200 8 10 9 false true ∧
    ¬ At 275 200 8 10 10 true false ∧ At 275 275 8 10 10 true false := by
  simp only [← decision105]
  decide

def chronology : Prop :=
  (∀ (a : UnilateralExercise.Agreement Nat Nat) (n : UnilateralExercise.Notice a)
      (act : Nat) (target : Target String Nat) (id basis : String) (extent : Extent) (order : Nat),
    (a.reference ≠ target.contract ∨ n.act ≠ act ∨ a.effectiveDay n = none) →
      noticeRecord a n act target id basis extent order = none) ∧
  (∀ (b : Book String Nat) (e : Consequence String Nat Nat) (cut seen : Surety.Moment),
    seen.before cut = false → cut.before e.arises = true → b.consequence e cut seen = .ok none)

theorem records : chronology := ⟨BookPointLoss.noRecord,BookPointLoss.before⟩

end Obligations.Audit.BookEndCuts
