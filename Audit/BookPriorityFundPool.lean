import Audit.BookBoundaryTests
import Obligations.StatutoryTransfer
namespace Obligations.Audit.BookPriorityFund
open ClaimTransfer
variable {K P : Type}
open Statutory

structure Line where
  balance : Nat
  acquired : Nat

def realizes (x : Line) (n : Nat) :=
  (statutoryScope (.amount n) .ordinary).divide x.balance true false = .ok ⟨x.acquired,false⟩

inductive Split : List Line → Nat → Prop
  | nil : Split [] 0
  | cons {x xs n rest} : realizes x n → Split xs rest → Split (x::xs) (n+rest)

def total : List Line → Nat
  | [] => 0
  | x::xs => x.acquired + total xs

def valid (xs : List Line) := ∀ x ∈ xs, x.acquired ≤ x.balance
def slack (xs : List Line) := ∃ x ∈ xs, x.acquired = x.balance

theorem single (x : Line) (n : Nat) :
    realizes x n ↔ min n x.balance = x.acquired := by
  simp [realizes,fundedAmount]

theorem lower (xs : List Line) (n : Nat) (h : Split xs n) :
    valid xs ∧ total xs ≤ n ∧ (n = total xs ∨ slack xs) := by
  induction h with
  | nil => simp [valid,total]
  | @cons x xs amount rest one tail ih =>
    rw [single] at one
    simp only [total,valid,List.mem_cons,slack] at *
    refine ⟨fun y m => ?_,by omega,?_⟩
    · rcases m with e|m
      · subst y; omega
      exact ih.1 y m
    by_cases t : x.acquired = x.balance
    · exact .inr ⟨x,.inl rfl,t⟩
    have eq : amount = x.acquired := by clear ih; omega
    rcases ih.2.2 with z|⟨y,m,z⟩
    · left; rw [eq,z]
    exact .inr ⟨y,.inr m,z⟩

theorem minimal (xs : List Line) (h : valid xs) : Split xs (total xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons ((single ..).mpr (Nat.min_eq_left (h x (by simp))))
      (ih (fun y m => h y (by simp [m])))

end Obligations.Audit.BookPriorityFund
