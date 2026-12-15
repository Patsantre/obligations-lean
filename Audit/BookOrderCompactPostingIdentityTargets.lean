import Audit.BookOrderCompactPostingIdentityResolve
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

def onSide (p : Pair P) (side : Bool) := if side then p.active else p.passive

theorem listed (base : List (Row P)) (ps : List (Pair P)) (p : Pair P)
    (m : p ∈ ps) (side : Bool) :
    onSide p side ∈ (rowsOf base ps).map (·.target) := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    rw [rowsOf,List.map_cons,List.map_cons]
    rcases List.mem_cons.mp m with rfl|e
    · cases side
      · exact .tail _ (.head _)
      exact .head _
    exact .tail _ (.tail _ (ih e))

theorem recordedTarget (z : Snapshot P) (r : Setoff.Result P) (run : resultOf z = .ok r)
    (ok : r.book.records = z.records) (p : Pair P) (m : p ∈ pairs r) (side : Bool) :
    onSide p side ∈ subjects z := by
  have eq := (exactPairs z.input r (Setoff.evaluate_paired _ _ _ _ run)).1
  have h := listed (baseRows z.input) (pairs r) p m side
  rw [eq,ok] at h
  exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ h)

theorem catalogTarget (cs : List (Card P)) (ts : List (Target P)) (ds : List DebtId)
    (ok : checkIndex cs ts ds = true) (c : Card P) (h : c ∈ cs) (t : Target P) (m : t ∈ ts) :
    code t = code c.target ↔ t = c.target := by
  have v := (index_exact ..).mp ok
  obtain ⟨u,k,rfl⟩ := v.2.1 t m
  constructor
  · intro e
    rw [e,v.1 c h] at k
    cases k
    rfl
  exact congrArg code

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
