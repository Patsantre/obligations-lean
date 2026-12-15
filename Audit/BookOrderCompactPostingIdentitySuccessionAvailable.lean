import Audit.BookOrderCompactPostingIdentitySuccessionDemand
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

def unallocated (t : Target P) (d : Path.Deed P) :=
  r.remaining t (Path.date d) (.part (Path.scope d))

def openAt (t : Target P) (d : Path.Deed P) :=
  unallocated r t d = .ok ((Path.scope d).hi - (Path.scope d).lo)

def inspectDates (t : Target P) : List (Path.Deed P) → Except Issue Bool
  | [] => .ok true
  | d :: ds => do
    let n ← (unallocated r t d).mapError Issue.ledger
    let k ← inspectDates t ds
    return decide (n = (Path.scope d).hi - (Path.scope d).lo) && k

theorem inspectDates_exact (t : Target P) (ds : List (Path.Deed P)) :
    inspectDates r t ds = .ok true ↔ ∀ d ∈ ds, openAt r t d := by
  induction ds with
  | nil => simp [inspectDates]
  | cons d ds ih =>
    rw [List.forall_mem_cons,← ih,openAt]
    cases h : unallocated r t d <;> cases k : inspectDates r t ds <;>
      simp [inspectDates,h,k,Except.mapError,bind,Except.bind,pure,Except.pure]

def available :=
  ∀ f, reg (address q) = some (.sequence f) →
    ∀ d ∈ Path.visible q.span.cut f, openAt r f.source.target d

def inspectScope : Except Issue Bool :=
  match reg (address q) with
  | some (.sequence f) => inspectDates r f.source.target (Path.visible q.span.cut f)
  | _ => .ok true

theorem inspectScope_exact : inspectScope reg r q = .ok true ↔ available reg r q := by
  cases h : reg (address q) with
  | none => simp [available,inspectScope,h]
  | some m => cases m <;> simp [available,inspectScope,h,inspectDates_exact]

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
