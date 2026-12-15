import Audit.BookOrderCompactPostingIdentityPrepared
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)

local notation "cs" => catalog files old new js
local notation "ts" => subjects old ++ subjects new
local notation "ds" => references files js watch eqs qs es
local notation "indices" => sources files js

def acceptsLink (z : Prepared) (f : Source files → String) :=
  z.admissible && together files f watch eqs js qs es z.prior z.revised

def explained (f : Source files → String) (xs : List Adjustment) :=
  ∃ r s, resultOf old = .ok r ∧ resultOf new = .ok s ∧ report r s = xs ∧
    new.input.seen.before old.input.seen = false ∧ sound (returns files f js) ∧
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      inHistory files f watch js old vs (overlapParts r s) ∧
      inHistory files f watch js new vs (overlapParts r s)

theorem prepared_iff (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (z : Prepared) (hz : prepare old new = .ok z) (f : Source files → String)
    (xs : List Adjustment) :
    acceptsLink files watch eqs js qs es z f = true ∧ z.reportRows = xs ↔
      explained files watch eqs js old new f xs := by
  obtain ⟨r,s,i,j,a,b,w,u,v,k⟩ := (prepare_exact ..).mp hz
  have h : cross files f watch eqs js qs es old new = .ok (xs,true) ↔
      explained files watch eqs js old new f xs := cross105 _ _ _ _ _ _ _ _ _ cj cq ce xs
  rw [← h]
  simp only [cross,a,b,bind,Except.bind]
  rw [automatic105 _ _ _ _ _ _ _ _ _ cj cq ce,← dual105 _ _ _ _ _ _ _ _ _ cj cq ce]
  have g : generate (extend old (overlapParts r s)) (extend new (overlapParts r s)) =
      .ok (report r s) := (generate_exact ..).mpr ⟨r,s,a,b,rfl⟩
  simp [acceptsLink,w,k,g,dual,u,v,bind,Except.bind,pure,Except.pure,and_assoc,and_comm,and_left_comm]
  intros; rfl

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
