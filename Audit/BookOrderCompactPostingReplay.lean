import Audit.BookOrderCompactPostingRevision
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

theorem stripPairs (b : Discharge.Book String P) (ids : List String) (ps : List (Pair P))
    (covered : ∀ p ∈ ps, ids.contains p.item.declaration = true) :
    Setoff.sourceBook {b with records := rowsOf b.records ps} ids = Setoff.sourceBook b ids := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have step := ih (fun q h => covered q (List.mem_cons_of_mem _ h))
    simp only [Setoff.sourceBook,rowsOf,List.filter_cons,left,right,covered p (.head _),
      Bool.not_true, Bool.false_eq_true, if_false] at step ⊢
    exact step

theorem replay (z : InputBook P) (ps : List (Pair P))
    (covered : ∀ p ∈ ps, (z.declarations.eraseDups.map (·.id)).contains p.item.declaration = true) :
    Setoff.evaluate {z.book with records := rowsOf z.book.records ps} z.declarations z.seen =
      Setoff.evaluate z.book z.declarations z.seen :=
  Setoff.evaluate_clean _ _ _ _ (stripPairs _ _ _ covered)

end Posting
end History
end Obligations.Audit.FiniteConsistency
