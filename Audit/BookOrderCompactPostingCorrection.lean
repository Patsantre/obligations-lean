import Audit.BookOrderCompactPostingCheck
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
variable (files : J → Dossier P B) (identify : Source files → String)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

local notation "rs" => returns files identify js
local notation "points" => point files identify
variable (old new : Snapshot P)

variable (xs : List Adjustment)
def correction : Except (Damages.Issue String) Bool := do
  let ok ← dual files identify watch eqs js qs es old new
  let sums ← reconcile old.input new.input xs
  return !new.input.seen.before old.input.seen && ok && sums

theorem correction105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    correction files identify watch eqs js qs es old new xs = .ok true ↔
      (new.input.seen.before old.input.seen = false ∧
        shared files identify watch eqs js old new) ∧
      ∃ r s, resultOf old = .ok r ∧ resultOf new = .ok s ∧
        ∀ x ∈ xs, x.active = (credited s x : Int) - credited r x ∧ x.passive = x.active := by
  unfold resultOf
  rw [← dual105 files identify watch eqs js qs es old new cj cq ce,← reconcile_exact]
  cases h : dual files identify watch eqs js qs es old new <;>
    cases k : reconcile old.input new.input xs <;>
    simp [correction,h,k,bind,Except.bind,pure,Except.pure]

end Posting
end History
end Obligations.Audit.FiniteConsistency
