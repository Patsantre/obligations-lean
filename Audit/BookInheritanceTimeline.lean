import Audit.BookInheritanceRange
import Audit.BookBridgeSolution
namespace Obligations.Audit.BookInheritance
open StatutoryDebt

inductive History (who : P) (cap : Nat) : Nat → List Row → Prop
  | nil (used) : History who cap used []
  | cons {r : Row} {xs : List Row} {used u : Nat} :
      used ≤ u → r.usedMin ≤ u → u ≤ r.usedMax →
      (Holder.mk who (.estate (some cap))).amount r.balance u = .ok r.award →
      History who cap u xs → History who cap used (r::xs)

def choose (r : Row) (cap used : Nat) :=
  if r.award = r.balance then max r.usedMin used else cap-r.award

def test (cap used : Nat) : List Row → Bool
  | [] => true
  | r::xs =>
    let u := choose r cap used
    decide (used ≤ u ∧ r.usedMin ≤ u ∧ u ≤ r.usedMax ∧ u ≤ cap ∧ min r.balance (cap-u) = r.award)
      && test cap u xs

theorem shrink (who : P) (cap a b : Nat) (xs : List Row)
    (h : History who cap b xs) (le : a ≤ b) : History who cap a xs := by
  cases h with
  | nil => exact .nil _
  | cons m l u p next => exact .cons (Nat.le_trans le m) l u p next

theorem amount (who : P) (r : Row) (cap u : Nat) :
    (Holder.mk who (.estate (some cap))).amount r.balance u = .ok r.award ↔
      u ≤ cap ∧ min r.balance (cap-u) = r.award := by
  simp [Holder.amount,Surety.Heir.available]
  split <;> simp_all <;> omega

theorem timeline (who : P) (cap used : Nat) (xs : List Row) :
    test cap used xs = true ↔ History who cap used xs := by
  induction xs generalizing used with
  | nil => exact ⟨fun _ => .nil _,fun _ => rfl⟩
  | cons r xs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨⟨a,b,c,p⟩,next⟩
      exact .cons a b c ((amount ..).mpr p) next
    intro h
    cases h with
    | cons l a b p next =>
      rw [amount] at p
      refine ⟨?_,shrink who cap _ _ xs next ?_⟩ <;> unfold choose <;> split <;> omega

end Obligations.Audit.BookInheritance
