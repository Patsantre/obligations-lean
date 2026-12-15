import Audit.BookOrderCompactPostingReport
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

def automatic : Except (Damages.Issue String) (List Adjustment × Bool) := do
  let xs ← generate old new
  let ok ← fullReview files identify watch eqs js qs es old new xs
  return (xs,ok)

theorem automatic105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (xs : List Adjustment) :
    automatic files identify watch eqs js qs es old new = .ok (xs,true) ↔
      generate old new = .ok xs ∧ new.input.seen.before old.input.seen = false ∧
        shared files identify watch eqs js old new := by
  have step : automatic files identify watch eqs js qs es old new = .ok (xs,true) ↔
      generate old new = .ok xs ∧ fullReview files identify watch eqs js qs es old new xs = .ok true := by
    cases h : generate old new with
    | error e => simp [automatic,h,bind,Except.bind]
    | ok ys =>
      by_cases eq : ys = xs
      · subst ys
        cases k : fullReview files identify watch eqs js qs es old new xs <;>
          simp [automatic,h,k,bind,Except.bind,pure,Except.pure]
      cases k : fullReview files identify watch eqs js qs es old new ys <;>
        simp [automatic,h,k,bind,Except.bind,pure,Except.pure,eq]
  rw [step,full105 _ _ _ _ _ _ _ _ _ _ cj cq ce,generate_exact]
  refine and_congr_right (fun g => ?_)
  obtain ⟨r,s,h,k,rfl⟩ := g
  obtain ⟨w,i,j⟩ := report_exact r s
  exact ⟨And.left,fun z => ⟨z,r,s,h,k,w,i,j,everyDate _ _ _ i j w⟩⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
