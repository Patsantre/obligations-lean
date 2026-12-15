import Audit.BookTraceLoanAllocatedTogether
import Audit.BookTraceLoanAllocatedDelta
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Example.Shifted
def varying (n : Nat) : Contract :=
  {splitDue with allocation := fun i =>
    match i with
    | 0 => [(1,300)]
    | 1 => [(1,100)]
    | _ => [(1,1000-n),(2,n)]}

def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => ⟨0,Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ

theorem enumerated (n : Nat) (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨v,h⟩
    rw [indices]
    cases v with
    | zero => exact List.Mem.head _
    | succ k =>
      let a : Fin n := ⟨k,Nat.lt_of_succ_lt_succ h⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ih a,rfl⟩)

def casesAt (i : Fin 401) := varying i.val
def grid := Allocated.verify docs (fun _ => false) (fun _ : Fin 401 => ()) casesAt
  .afterLast (fun _ => true) [()] (indices 401)

theorem grid_exact : grid = true ↔ Allocated.uniform docs (fun _ => false)
    (fun _ : Fin 401 => ()) casesAt .afterLast (fun _ => True) :=
  by
    have e := Allocated.verify_exact docs (fun _ => false) (fun _ : Fin 401 => ()) casesAt
      .afterLast (fun _ => true) [()] (indices 401) (by intro i; cases i; simp) (enumerated 401)
    simpa only [grid,eq_self] using e
end Example.Shifted

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
