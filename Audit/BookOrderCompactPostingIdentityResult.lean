import Audit.BookOrderCompactPostingIdentityReview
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

variable [DecidableEq (Source files)]
theorem assess105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (out : Outcome (Source files)) (h : assess files watch eqs js qs es old new = .ok out) :
    correct files watch eqs js qs es old new out := by
  have v := reason_exact cs (ts) ds
  unfold assess at h
  cases e : diagnoseIndex cs (ts) ds with
  | some g =>
    rw [e] at h v
    cases h
    exact v
  | none =>
    rw [e] at h v
    simp only at h
    split at h
    · next k =>
        cases h
        exact ⟨v,no_price _ _ _ _ _ _ _ _ cj v k⟩
    next k =>
      cases u : resolve files watch eqs js qs es old new with
      | error err => rw [u] at h; contradiction
      | ok p =>
        rcases p with ⟨xs,d⟩
        rw [u] at h
        cases h
        refine ⟨?_,resolve105 _ _ _ _ _ _ _ _ cj cq ce xs d u,?_⟩
        · cases l : proposals files watch eqs js qs es old new with
          | nil => rw [l] at k; exact False.elim (k rfl)
          | cons f fs =>
            exact ⟨f,(proposals_exact _ _ _ _ _ _ _ _ cj f).mp (by rw [l]; exact .head _)⟩
        intro f ys sol
        obtain ⟨fs,w,_⟩ := (search105 _ _ _ _ _ _ _ _ cj cq ce f ys).mpr sol
        rw [resolve,w] at u
        exact congrArg Prod.fst (Except.ok.inj u)

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
