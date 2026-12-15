import Audit.BookOrderMeasure
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices

open Subsidiary (Portion)
open PortionPartitionConsistency
variable (xs : List (Offer P)) (d : Debt String) (t : Title P)

def acquired (p : Portion) :=
  p.covered (regions xs d (through t)) - p.covered (regions xs d (blocker t))

theorem counted (lo n : Nat) :
    unitSum (fun u => if hit xs d (through t) u then 1 else 0) lo n =
    unitSum (fun u => if hit xs d (blocker t) u then 1 else 0) lo n +
    unitSum (fun u => if owner xs d u = some t then 1 else 0) lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unitSum,unitSum,unitSum,ih]
    have sub : hit xs d (blocker t) (lo+n) = true → hit xs d (through t) (lo+n) = true := by
      simp only [hit_exact,blocker,Bool.and_eq_true]
      exact fun ⟨x,m,a,h,_⟩ => ⟨x,m,a,h⟩
    have eq := measure_point xs d t (lo+n)
    split <;> split <;> split <;> first | omega | simp_all

theorem amount_exact (p : Portion) :
    acquired xs d t p = unitSum (fun u => if owner xs d u = some t then 1 else 0)
      p.lo (p.hi - p.lo) := by
  rw [acquired,covered_exact,covered_exact]
  have h := counted xs d t p.lo (p.hi-p.lo)
  unfold hit at h
  rw [h,Nat.add_sub_cancel_left]

theorem complete_amount (x : Offer P) (ok : honors (owner xs) x) :
    acquired xs x.debt x.title ⟨x.lo,x.hi⟩ = x.hi - x.lo := by
  rw [amount_exact]
  have all (n : Nat) (le : n ≤ x.hi - x.lo) :
      unitSum (fun u => if owner xs x.debt u = some x.title then 1 else 0) x.lo n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unitSum,ih (by omega),if_pos (ok _ ⟨rfl,by omega,by omega⟩)]
  exact all _ (Nat.le_refl _)
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
