import Audit.BookOrderRivalFinal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority

namespace Table
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def lookup (k : A) : List (A × B) → Option B
  | [] => none
  | x :: xs => if k = x.1 then some x.2 else lookup k xs

def coherent (xs : List (A × B)) :=
  ∃ f : A → Option B, ∀ x ∈ xs, f x.1 = some x.2

def test (xs : List (A × B)) :=
  xs.all fun x => decide (lookup x.1 xs = some x.2)

theorem covered (xs : List (A × B)) (f : A → Option B)
    (ok : ∀ x ∈ xs, f x.1 = some x.2) (x : A × B) (m : x ∈ xs) :
    lookup x.1 xs = some x.2 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lookup]
    split
    · rename_i eq
      exact (ok y (.head _)).symm.trans ((congrArg f eq.symm).trans (ok x m))
    rename_i ne
    exact ih (fun z hz => ok z (.tail _ hz))
      ((List.mem_cons.mp m).resolve_left (fun e => ne (congrArg Prod.fst e)))

theorem exact_test (xs : List (A × B)) : test xs = true ↔ coherent xs := by
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun k => lookup k xs,h⟩,fun ⟨f,h⟩ => covered xs f h⟩

theorem single (xs : List (A × B)) (ok : coherent xs) {k : A} {x y : B}
    (a : (k,x) ∈ xs) (b : (k,y) ∈ xs) : x = y := by
  obtain ⟨f,h⟩ := ok
  exact Option.some.inj ((h _ a).symm.trans (h _ b))
end Table
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
