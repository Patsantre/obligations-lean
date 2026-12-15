import Audit.BookOrderDocuments
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Portfolio

def literal (seller buyers : Nat) : List Sale → Prop
  | [] => True
  | x :: xs => ∃ s b : Nat, s ≤ seller ∧ b ≤ buyers ∧ s + b = x.balance ∧
      x.acquired ≤ s ∧ s - x.acquired = x.balance - x.acquired ∧
      literal (s - x.acquired) (b + x.acquired) xs

theorem cleared (x : Sale) (s b : Nat) (eq : s + b = x.balance) (room : x.acquired ≤ s) :
    s - x.acquired = x.balance - x.acquired ↔ b = 0 := by omega

def strictTest (seller : Nat) : List Sale → Bool
  | [] => true
  | x :: xs => decide (x.balance ≤ seller ∧ x.acquired ≤ x.balance) &&
      strictTest (x.balance - x.acquired) xs

theorem strict_exact (seller buyers : Nat) (xs : List Sale) :
    strictTest seller xs = true ↔ literal seller buyers xs := by
  induction xs generalizing seller buyers with
  | nil => simp [strictTest,literal]
  | cons x xs ih =>
    rw [strictTest,literal,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hs,hx⟩,tail⟩
      exact ⟨x.balance,0,hs,Nat.zero_le _,rfl,hx,rfl,(ih _ _).mp tail⟩
    rintro ⟨s,b,hs,_,eq,hx,full,tail⟩
    have zero := (cleared x s b eq hx).mp full
    rw [full] at tail
    exact ⟨⟨by omega,by omega⟩,(ih _ _).mpr tail⟩

theorem weak_of_literal (seller buyers : Nat) (xs : List Sale)
    (h : literal seller buyers xs) : ledger seller buyers xs := by
  induction xs generalizing seller buyers with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨s,b,hs,hb,eq,hx,_,tail⟩ := h
    exact ⟨s,b,hs,hb,eq,hx,ih _ _ tail⟩

example : test 800 [⟨800,600⟩,⟨800,200⟩] = true ∧
    strictTest 800 [⟨800,600⟩,⟨800,200⟩] = false ∧
    strictTest 800 [⟨800,600⟩,⟨200,200⟩] = true := by decide

end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
