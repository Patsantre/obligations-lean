import Audit.BookOrderFormCommonUnionCalendarCycle
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar

variable {T : Type} [DecidableEq T] (f g : Nat → T)

def scan : Nat → Option Nat
  | 0 => none
  | n+1 => match scan n with
    | some i => some i
    | none => if f n = g n then none else some n

theorem clear (n : Nat) : scan f g n = none ↔ ∀ i, i < n → f i = g i := by
  induction n with
  | zero => simp [scan,Nat.not_lt_zero]
  | succ n ih =>
    rw [scan]
    cases h : scan f g n with
    | some i =>
      refine iff_of_false (by simp) ?_
      intro same
      have := ih.mpr (fun j k => same j (by omega))
      rw [h] at this
      contradiction
    | none =>
      have prior := ih.mp h
      simp only [ite_eq_left_iff]
      constructor
      · intro e i bound
        by_cases k : i < n
        · exact prior i k
        have eq : i = n := by omega
        subst i
        by_cases eq : f n = g n
        · exact eq
        have := e eq
        contradiction
      intro same ne
      exact False.elim (ne (same n (by omega)))

theorem first (n i : Nat) (e : scan f g n = some i) :
    i < n ∧ f i ≠ g i ∧ ∀ j, j < i → f j = g j := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at e
    cases h : scan f g n with
    | some j =>
      rw [h] at e
      cases e
      exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    | none =>
      rw [h] at e
      dsimp only at e
      split at e
      · contradiction
      rename_i ne
      cases e
      exact ⟨Nat.lt_succ_self _,ne,(clear ..).mp h⟩

def compareDays {x y : Nat → T} (a : Cycle x) (b : Cycle y) := scan x y (limit a b)

theorem exact_days {x y : Nat → T} (a : Cycle x) (b : Cycle y) :
    compareDays a b = none ↔ x = y := by
  rw [compareDays,clear]
  exact ⟨beyond a b,fun e i _ => congrFun e i⟩

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
