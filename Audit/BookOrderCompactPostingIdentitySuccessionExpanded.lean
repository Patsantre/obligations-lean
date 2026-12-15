import Audit.BookOrderCompactPostingIdentitySuccessionGroup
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

def expandedBook (ss : List (Span P)) : Snapshot P := {z with spans := ss ++ z.spans}
def expandAll (xs : List (Demand P)) : Except Issue (List (Span P) × Bool) := do
  let result ← (resultOf z).mapError Issue.ledger
  sweepAll reg z result xs

def aligned (xs : List (Demand P)) (ss : List (Span P)) :=
  ∃ result, resultOf z = .ok result ∧ group reg z result xs ss

theorem expanded_exact (xs : List (Demand P)) (ss : List (Span P)) :
    expandAll reg z xs = .ok (ss,true) ↔ aligned reg z xs ss := by
  cases h : resultOf z with
  | error e => simp [expandAll,aligned,h,Except.mapError,bind,Except.bind]
  | ok t => simp [expandAll,aligned,h,Except.mapError,bind,Except.bind,group_exact]

def settled (a : State) (xs : List (Demand P)) :=
  ∀ x ∈ xs, ∀ m, reg (address x) = some m → ∀ v, derived x.span.cut z.input.seen m v →
    ∀ i, i < v.source.face → v.parties i = none → a (code v.source.target) x.span.cut i

theorem reflected (a : State) {requested : List (Demand P)} (xs : List (Demand P)) (ss : List (Span P)) (ps : List (Pair P))
    (ok : aligned reg z xs ss)
    (h : traced (addClaims (expandedBook z ss) requested) a ps) : settled reg z a xs := by
  obtain ⟨t,run,g⟩ := ok
  obtain ⟨u,e,_,_,all,_⟩ := h
  change resultOf z = .ok u at e
  rw [run] at e
  cases e
  intro x k m f v d
  obtain ⟨s,a1,n,a2,w,a3,a4,a5⟩ := member _ _ _ _ _ _ g k
  rw [f] at a2
  cases a2
  rw [← compute_exact,(compute_exact ..).mpr d] at a3
  cases a3
  subst s
  exact carried _ _ _ _ a5 (all _ (List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ a1)))

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
