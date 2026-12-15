import Audit.BookLivingMath
namespace Obligations.Audit.BookLiving
open MaintenanceIndexation
open CurrencyClause (Nominal Rounding)

theorem proportional (p : Purpose) (direct : p ≠ .otherPayment) (base n : Nat)
    (old now : Positive) (up : old.val ≤ now.val) :
    installmentAmount p base (standard old now base) none .exact = .ok n ↔
      base*now.val = n*old.val := by
  rw [indexed _ direct]
  simp [Nat.max_eq_left (Nat.mul_le_mul_left base up)]

theorem excluded (base : Nat) (m : Method) (term : Option Nat) (r : Rounding) :
    installmentAmount .otherPayment base m term r = .error .outsideArticle318 := rfl

theorem floor_bound (p : Purpose) (direct : p ≠ .otherPayment) (base prior n : Nat)
    (old now : Positive) (term : Option Nat)
    (h : installmentAmount p base (standard old now prior) term .exact = .ok n) :
    base ≤ n ∧ prior ≤ n ∧ term.getD 0 ≤ n ∧ base*now.val ≤ n*old.val := by
  rw [indexed _ direct] at h
  have cancel (x : Nat) (e : x*old.val ≤ n*old.val) : x ≤ n := by
    rw [Nat.mul_comm,Nat.mul_comm n] at e
    exact Nat.le_of_mul_le_mul_left e old.property
  have l := cancel (max base prior) (by omega)
  have g := cancel (term.getD 0) (by omega)
  omega

theorem normalized (p : Purpose) (direct : p ≠ .otherPayment) (prior n : Nat)
    (old now : Positive) :
    installmentAmount p old.val (standard old now prior) none .exact = .ok n ↔
      max now.val (max old.val prior) = n := by
  rw [indexed _ direct]
  simp only [Option.getD,Nat.zero_mul,Nat.max_zero,Nat.mul_comm old.val now.val]
  have e (x y : Nat) : max (x*old.val) (y*old.val) = max x y * old.val := by
    rcases Nat.le_total x y with h | h
    · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_right _ h)]
    rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.mul_le_mul_right _ h)]
  rw [e]
  exact ⟨Nat.eq_of_mul_eq_mul_right old.property,congrArg (· * old.val)⟩

end Obligations.Audit.BookLiving
