import Audit.BookPauseLetters
namespace Obligations.Audit.BookCap
open IndependentGuarantee IndependentGuarantee.GuarantorLiability
variable {K P : Type}

structure Line where
  interest : Nat
  delay : Nat
  other : Nat
  deriving DecidableEq

def gross (a : Line) := max a.interest a.delay + a.other

theorem standard (a : Line) (c : Conduct) :
    applyLimit (a.interest + excessLoss a.interest a.delay + a.other) none c =
      .ok (gross a) := by
  rw [noDoubleRecovery]
  rfl

theorem limited (a : Line) (room : Nat) :
    applyLimit (gross a) (some room) .absenceOfIntentProved =
      .ok (min (gross a) room) := by
  simp [applyLimit,pure,Except.pure,bind,Except.bind]
  split <;> simp_all <;> omega

theorem gap (a : Line) (room : Nat) :
    applyLimit (gross a) (some room) .unresolved = .error .limit ↔ room < gross a := by
  simp [applyLimit,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw]
  split <;> simp_all <;> rfl

structure Allocation where
  claim : Line
  amount : Nat
  deriving DecidableEq

def demand : List Line → Nat
 | [] => 0
 | x::xs => gross x + demand xs

def total : List Allocation → Nat
 | [] => 0
 | x::xs => x.amount + total xs

def capped (xs : List Allocation) := ∀ x ∈ xs, x.amount ≤ gross x.claim
def full (xs : List Allocation) := ∀ x ∈ xs, x.amount = gross x.claim

theorem total_le (xs : List Allocation) (h : capped xs) :
    total xs ≤ demand (xs.map Allocation.claim) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun a m => h a (by simp [m]))

theorem saturated (xs : List Allocation) (h : capped xs) :
    total xs = demand (xs.map Allocation.claim) ↔ full xs := by
  induction xs with
  | nil => simp [total,demand,full]
  | cons x xs ih =>
    have u := h x (by simp)
    have v : capped xs := fun a m => h a (by simp [m])
    have b := total_le xs v
    have eq : full (x::xs) ↔ x.amount = gross x.claim ∧ full xs := by simp [full]
    rw [eq,← ih v]
    simp only [total,List.map,demand]
    omega

end Obligations.Audit.BookCap
