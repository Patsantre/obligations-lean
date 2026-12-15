import Audit.BookOrderCompactPostingEvery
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
def fullReview : Except (Damages.Issue String) Bool := do
  let ok ← correction files identify watch eqs js qs es old new xs
  let all ← exhaustive old new xs
  return ok && all

theorem full105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    fullReview files identify watch eqs js qs es old new xs = .ok true ↔
      (new.input.seen.before old.input.seen = false ∧
        shared files identify watch eqs js old new) ∧
      ∃ r s, resultOf old = .ok r ∧ resultOf new = .ok s ∧
        accurate xs r s ∧ covers xs r.entries ∧ covers xs s.entries ∧
        ∀ id cut, let delta := (toDate s id cut : Int) - toDate r id cut
                  lookupChange xs id cut = (delta,delta) := by
  have step : fullReview files identify watch eqs js qs es old new xs = .ok true ↔
      correction files identify watch eqs js qs es old new xs = .ok true ∧
      exhaustive old new xs = .ok true := by
    cases h : correction files identify watch eqs js qs es old new xs <;>
      cases k : exhaustive old new xs <;>
      simp [fullReview,h,k,bind,Except.bind,pure,Except.pure]
  rw [step,correction105 _ _ _ _ _ _ _ _ _ _ cj cq ce,exhaustive_exact]
  constructor
  · rintro ⟨⟨h,r,s,u,v,w⟩,r',s',x,y,i,j⟩
    rw [u] at x
    rw [v] at y
    cases x
    cases y
    exact ⟨h,r,s,u,v,w,i,j,everyDate xs r s i j w⟩
  rintro ⟨h,r,s,u,v,w,i,j,_⟩
  exact ⟨⟨h,r,s,u,v,w⟩,r,s,u,v,i,j⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
