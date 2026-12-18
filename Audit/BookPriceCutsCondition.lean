import Audit.BookPriceCutsFile
namespace Obligations.Audit.BookPriceCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

def conditional (n : Nat) := {contract n with closing := Closing.onFullPrice}
def calendar (n m : Nat) := do
  let (_,x,d) ← settle (conditional n) (papers m) last
  return (x,d.scheduled purchased (evidence 2 6) last)

variable (n m : Nat)
theorem paid :
    calendar n m =
      .ok (if n = 0 then (.paidPrice,.ok (some (tick 1)))
           else if n ≤ m then (.paidPrice,.ok (some (tick 4)))
           else (.waitingForPrice,.ok none)) := by
  have a : (conditional n).mutual (papers m).declarations (conditional n).document .contract last =
      some ⟨48,1⟩ := rfl
  have b : (conditional n).consideration (papers m) ⟨48,1⟩ last last = .ok (value n m) :=
    quoted n m
  simp only [calendar,settle,a,b,bind,Except.bind,pure,Except.pure]
  by_cases z : n = 0
  · subst n
    rfl
  · by_cases h : n ≤ m <;> simp only [value,beq_iff_eq,z,h,if_true,if_false] <;> rfl

theorem distinct :
    calendar n m ≠ .ok (.paidPrice,.ok (some (tick 3))) ∧
    (calendar n m = .ok (.waitingForPrice,.ok none) ↔ m < n) := by
  rw [paid]
  by_cases z : n = 0 <;> by_cases h : n ≤ m <;> simp [z,h,tick] <;> omega

theorem restore (x y : Nat) :
    (value n m).balance = some x ∧ (value n m).excess = some y ↔
      n + y = m + x ∧ (x = 0 ∨ y = 0) := by
  have a := accounting n m
  rw [a.1,a.2.1]
  simp only [Option.some.injEq]
  omega

end Obligations.Audit.BookPriceCuts
