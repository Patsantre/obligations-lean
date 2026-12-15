import Audit.BookOrderCompactPostingIdentityResult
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

def positive {I : Type} : Outcome I → Bool
  | .calculated _ (.unique _) | .calculated _ (.ambiguous _ _) => true
  | _ => false

variable [DecidableEq (Source files)]
theorem existence105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    (∃ o, assess files watch eqs js qs es old new = .ok o ∧ positive o = true) ↔
      ∃ f xs, solution files watch eqs js qs es old new f xs := by
  constructor
  · rintro ⟨o,h,p⟩
    have d := assess105 _ _ _ _ _ _ _ _ cj cq ce o h
    cases o with
    | index | noPrice => contradiction
    | calculated xs v =>
      cases v with
      | none => contradiction
      | unique f => exact ⟨f,xs,d.2.1.1⟩
      | ambiguous f g => exact ⟨f,xs,d.2.1.1⟩
  rintro ⟨f,xs,h⟩
  obtain ⟨fs,k,m⟩ := (search105 _ _ _ _ _ _ _ _ cj cq ce f xs).mpr h
  have candidate := (proposals_exact _ _ _ _ _ _ _ _ cj f).mpr h.1
  have nonempty : (proposals files watch eqs js qs es old new).isEmpty = false := by
    cases l : proposals files watch eqs js qs es old new with
    | nil => rw [l] at candidate; contradiction
    | cons => rfl
  have clean := (exists_index ..).mpr h.1.1
  obtain ⟨u,w,_⟩ := (index_conditions ..).mp clean
  have done : diagnoseIndex cs (ts) ds = none := by
    simp only [diagnoseIndex,(singleCards ..).mpr u,(allFound ..).mpr ⟨u,w⟩,clean,Bool.not_true,Bool.false_eq_true,if_false]
  have v := verdict_exact indices (sources_all files js cj) fs
  refine ⟨.calculated xs (decideLinks indices fs),?_,?_⟩
  · simp [assess,done,nonempty,resolve,k,Except.map]
  cases e : decideLinks indices fs with
  | none => rw [e] at v; exact False.elim (v f m)
  | unique | ambiguous => rfl

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
