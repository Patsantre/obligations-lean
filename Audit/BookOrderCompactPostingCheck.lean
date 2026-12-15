import Audit.BookOrderCompactPostingTwo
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

def dual : Except (Damages.Issue String) Bool := do
  let x ← compileSnapshot old
  let y ← compileSnapshot new
  return x.1 && y.1 && together files identify watch eqs js qs es x.2 y.2

def shared := sound rs ∧ ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
  (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
  compatible files identify watch js old vs ∧ compatible files identify watch js new vs

theorem dual105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    dual files identify watch eqs js qs es old new = .ok true ↔
      shared files identify watch eqs js old new := by
  have step : dual files identify watch eqs js qs es old new = .ok true ↔
      ∃ x y, compileSnapshot old = .ok (true,x) ∧ compileSnapshot new = .ok (true,y) ∧
      together files identify watch eqs js qs es x y = true := by
    cases h : compileSnapshot old with
    | error e => simp [dual,h,bind,Except.bind]
    | ok x =>
      rcases x with ⟨i,x⟩
      cases k : compileSnapshot new with
      | error e => simp [dual,h,k,bind,Except.bind]
      | ok y =>
        rcases y with ⟨j,y⟩
        cases i <;> cases j <;> simp [dual,h,k,bind,Except.bind,pure,Except.pure]
  rw [step,shared]
  simp only [together_exact files identify watch eqs js qs es cj cq ce,compatible_exact]
  constructor
  · rintro ⟨x,y,h,k,u,vs,v,w,m,n⟩
    exact ⟨u,vs,v,w,⟨x,h,m⟩,⟨y,k,n⟩⟩
  rintro ⟨u,vs,v,w,⟨x,h,m⟩,⟨y,k,n⟩⟩
  exact ⟨x,y,h,k,u,vs,v,w,m,n⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
