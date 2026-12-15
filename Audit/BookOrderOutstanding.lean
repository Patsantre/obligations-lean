import Audit.BookOrderUnitJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices

open Subsidiary (Portion)
open PortionPartitionConsistency
variable (xs : List (Offer P)) (d : Debt String) (t : Title P)

variable (paid : List Portion)
def touched (u : Nat) := paid.any (·.has u)
def live (p : Portion) :=
  p.covered (paid ++ regions xs d (through t)) -
  p.covered (paid ++ regions xs d (blocker t))

theorem any_append (ys : List Portion) (u : Nat) :
    (paid ++ ys).any (·.has u) = (touched paid u || touched ys u) := by
  induction paid with
  | nil => rfl
  | cons x tail ih =>
    unfold touched at *
    simp [List.any,ih,Bool.or_assoc]

def unspent (u : Nat) := owner xs d u = some t ∧ touched paid u = false
instance (u : Nat) : Decidable (unspent xs d t paid u) := by unfold unspent; infer_instance

private theorem indicator (a b c : Bool) (win : Prop) [Decidable win]
    (sub : b = true → a = true) (eq : win ↔ a = true ∧ b ≠ true) :
    (if c || a then 1 else 0) =
      (if win ∧ c = false then 1 else 0) + (if c || b then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> simp_all [eq]

theorem live_exact (p : Portion) :
    live xs d t paid p =
      unitSum (fun u => if unspent xs d t paid u then 1 else 0) p.lo (p.hi-p.lo) := by
  rw [live,covered_exact,covered_exact]
  apply Nat.sub_eq_of_eq_add
  generalize p.hi-p.lo = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitSum,unitSum,unitSum,ih,any_append,any_append]
    let u := p.lo + n
    have sub : hit xs d (blocker t) u = true → hit xs d (through t) u = true := by
      simp only [hit_exact,blocker,Bool.and_eq_true]
      exact fun ⟨x,m,a,h,_⟩ => ⟨x,m,a,h⟩
    have eq := measure_point xs d t u
    have step := indicator _ _ (touched paid u) _ sub eq
    change _ + (if touched paid u || hit xs d (through t) u then 1 else 0) = _
    rw [step]
    exact Nat.add_add_add_comm _ _ _ _
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
