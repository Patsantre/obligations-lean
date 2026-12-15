import Audit.BookOrderShares
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

namespace Portfolio

structure Sale where
  balance : Nat
  acquired : Nat

def volume : List Sale → Nat
  | [] => 0
  | x :: xs => x.acquired + volume xs

/-- Each payment can reduce either the retained claim or earlier acquisitions. -/
def ledger (seller buyers : Nat) : List Sale → Prop
  | [] => True
  | x :: xs => ∃ s b : Nat, s ≤ seller ∧ b ≤ buyers ∧ s + b = x.balance ∧
      x.acquired ≤ s ∧ ledger (s - x.acquired) (b + x.acquired) xs

def capacity (limit : Nat) : List Sale → Prop
  | [] => True
  | x :: xs => x.balance ≤ limit ∧ x.acquired + volume xs ≤ x.balance ∧ capacity x.balance xs

theorem ledger_iff (seller buyers : Nat) (xs : List Sale) :
    ledger seller buyers xs ↔ volume xs ≤ seller ∧ capacity (seller + buyers) xs := by
  induction xs generalizing seller buyers with
  | nil => simp [ledger,capacity,volume]
  | cons x xs ih =>
    rw [ledger,volume,capacity]
    constructor
    · rintro ⟨s,b,hs,hb,eq,hq,tail⟩
      rw [ih,show s - x.acquired + (b + x.acquired) = x.balance by omega] at tail
      exact ⟨by omega,by omega,by omega,tail.2⟩
    rintro ⟨stock,limit,room,rest⟩
    let s := min seller x.balance
    let b := x.balance - s
    have e : s + b = x.balance := by omega
    have h : x.acquired + volume xs ≤ s := by omega
    refine ⟨s,b,Nat.min_le_left _ _,?_,e,by omega,?_⟩
    · omega
    rw [ih,show s - x.acquired + (b + x.acquired) = x.balance by omega]
    exact ⟨by omega,rest⟩

def test (limit : Nat) : List Sale → Bool
  | [] => true
  | x :: xs => decide (x.balance ≤ limit ∧ x.acquired + volume xs ≤ x.balance) && test x.balance xs

theorem test_exact (limit : Nat) (xs : List Sale) : test limit xs = true ↔ ledger limit 0 xs := by
  have eq (n) : test n xs = true ↔ capacity n xs := by
    induction xs generalizing n with
    | nil => simp [test,capacity]
    | cons x xs ih => simp only [test,capacity,Bool.and_eq_true,decide_eq_true_eq,ih,and_assoc]
  rw [eq,ledger_iff,Nat.add_zero]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs => exact Nat.le_trans h.2.1 h.1

end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
