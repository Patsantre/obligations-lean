import Audit.BookOrderOutstanding
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices

open Subsidiary (Portion)
open PortionPartitionConsistency
variable (xs : List (Offer P)) (d : Debt String) (t : Title P)

variable (paid : List Portion)
def free (p : Portion) := p.hi - p.lo - p.covered (paid ++ regions xs d (fun _ => true))

theorem remaining_unit (ok : settled xs) (u : Nat) :
    addUp (fun s => if unspent xs d s paid u then 1 else 0) (titles xs) +
      (if touched paid u then 1 else 0) =
      if touched paid u || hit xs d (fun _ => true) u then 1 else 0 := by
  by_cases e : touched paid u = true
  · simp only [unspent,e,Bool.true_eq_false,and_false,if_false,Bool.true_or,if_true]
    generalize titles xs = ts
    induction ts <;> simp_all [addUp]
  have no : touched paid u = false := Bool.eq_false_iff.mpr e
  simp only [unspent,no,and_true,Bool.false_or,Bool.false_eq_true,if_false,Nat.add_zero]
  exact assigned_unit xs d ok u

theorem all_live (ok : settled xs) (p : Portion) :
    addUp (fun s => live xs d s paid p) (titles xs) + p.covered paid =
      p.covered (paid ++ regions xs d (fun _ => true)) := by
  simp only [live_exact,covered_exact]
  generalize p.hi - p.lo = n
  induction n with
  | zero =>
    generalize titles xs = ts
    induction ts <;> simp_all [unitSum,addUp]
  | succ n ih =>
    simp only [unitSum]
    rw [exchange,Nat.add_add_add_comm,ih,any_append]
    exact congrArg (Nat.add _) (remaining_unit xs d paid ok (p.lo+n))

theorem paid_once (ok : settled xs) (p : Portion) :
    addUp (fun s => live xs d s paid p) (titles xs) + p.covered paid +
      free xs d paid p = p.hi - p.lo := by
  rw [all_live xs d paid ok,free]
  exact Nat.add_sub_of_le (limit _ _)
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
