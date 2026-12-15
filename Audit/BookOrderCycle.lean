import Audit.BookOrderChronology
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def pair (x y m n : Nat) (i : Bool) : Observation Edge :=
  ⟨[⟨1,⟨7,0⟩,x⟩,⟨2,⟨7,0⟩,y⟩],⟨7,0⟩,comparison ⟨7,0⟩ (if i then 1 else 0),if i then n else m⟩

def incompatible := pair 1 2 1 2

theorem local_but_not_global :
    passes incompatible [false,true] = true ∧
    feasible incompatible [false] = true ∧ feasible incompatible [true] = true ∧
    feasible incompatible [false,true] = false := by decide

theorem impossible : ¬∃ r, chronological r ∧ ∀ i, accepts (incompatible i) r := by
  intro h
  have yes := (global_exact _).mp h [false,true]
  rw [local_but_not_global.2.2.2] at yes
  contradiction

example : feasible (pair 1 2 1 3) [false,true] = true ∧
    feasible (pair 1 2 1 3) [true,false,true] = true ∧
    feasible (pair 1 2 0 0) [false,true] = true ∧
    feasible (pair 1 2 3 3) [false,true] = true ∧
    feasible (pair 1 1 1 1) [false,true] = true := by decide

example : possible [((⟨8,0⟩,0),(⟨7,0⟩,1))] (fun _ => true) = false ∧
    possible [((⟨7,0⟩,0),(⟨7,0⟩,0))] (fun _ => true) = false ∧
    possible [((⟨7,0⟩,0),(⟨7,1⟩,1))] (fun _ => true) = true := by decide
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
