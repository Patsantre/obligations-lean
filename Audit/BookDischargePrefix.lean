import Audit.BookWarningTests
import Audit.BookBandsUnion
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Line where
  unpaid : Band
  prior : List Band
  pending : List Band
  expected : Nat

def quantity (r : Line) (k : Nat) :=
  coveredUnits r.unpaid (r.prior ++ r.pending.take k)

theorem take_sub {α : Type} (xs : List α) (j k : Nat) (h : j ≤ k) :
    ∀ x ∈ xs.take j, x ∈ xs.take k := by
  induction xs generalizing j k with
  | nil => simp
  | cons a xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        intro x m
        simp only [List.take,List.mem_cons] at *
        exact m.imp_right (ih j k (by omega) x)

theorem monotone (r : Line) (j k : Nat) (h : j ≤ k) : quantity r j ≤ quantity r k := by
  apply BookBands.coverage_mono
  rintro i _ ⟨b,m,v⟩
  refine ⟨b,?_,v⟩
  rw [ChoiceLossBook.mem_append] at m ⊢
  exact m.imp_right (take_sub r.pending j k h b)

def search (r : Line) : Nat → Nat
  | 0 => 0
  | k+1 => if quantity r k < r.expected then k+1 else search r k

theorem bounded (r : Line) (n : Nat) : search r n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [search]; split <;> omega

theorem first (r : Line) (n : Nat) (existsAbove : r.expected ≤ quantity r n) :
    r.expected ≤ quantity r (search r n) ∧
    ∀ k, r.expected ≤ quantity r k → search r n ≤ k := by
  induction n with
  | zero => exact ⟨existsAbove,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [search]
    split
    next small =>
      refine ⟨existsAbove,?_⟩
      intro k h
      by_cases e : k ≤ n
      · have := monotone r k n e; omega
      omega
    next e => exact ih (by omega)

end Obligations.Audit.BookDischarge
