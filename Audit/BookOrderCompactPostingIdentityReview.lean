import Audit.BookOrderCompactPostingIdentityGaps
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

inductive Outcome (I : Type) where
  | index (reason : Gap)
  | noPrice
  | calculated (rows : List Adjustment) (verdict : Verdict I)

variable [DecidableEq (Source files)]
def assess : Except (Damages.Issue String) (Outcome (Source files)) :=
  match diagnoseIndex cs (ts) ds with
  | some g => .ok (.index g)
  | none =>
    if (proposals files watch eqs js qs es old new).isEmpty then .ok .noPrice
    else (resolve files watch eqs js qs es old new).map (fun p => .calculated p.1 p.2)

def correct : Outcome (Source files) → Prop
  | .index g => reason cs (ts) ds (some g)
  | .noPrice => (∃ g, faithful cs (ts) ds g) ∧
      ∃ x, ∀ id, sale files x id ∉ obligations old ++ obligations new
  | .calculated xs v => (∃ f, supportedBy files watch eqs js qs es old new f) ∧
      describes (fun f => solution files watch eqs js qs es old new f xs) v ∧
      (∀ f ys, solution files watch eqs js qs es old new f ys → ys = xs)

theorem no_price (cj : ∀ j, j ∈ js) (h : ∃ g, faithful cs (ts) ds g)
    (e : (proposals files watch eqs js qs es old new).isEmpty = true) :
    ∃ x, ∀ id, sale files x id ∉ obligations old ++ obligations new := by
  apply Classical.byContradiction
  intro denial
  have pick (x : Source files) : ∃ id, sale files x id ∈ obligations old ++ obligations new := by
    apply Classical.byContradiction
    intro miss
    exact denial ⟨x,fun id m => miss ⟨id,m⟩⟩
  let f := fun x => Classical.choose (pick x)
  have m := (proposals_exact files watch eqs js qs es old new cj f).mpr
    ⟨h,fun x => Classical.choose_spec (pick x)⟩
  cases k : proposals files watch eqs js qs es old new with
  | nil => rw [k] at m; contradiction
  | cons g gs => rw [k] at e; contradiction

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
