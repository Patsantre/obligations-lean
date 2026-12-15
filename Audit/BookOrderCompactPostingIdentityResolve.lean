import Audit.BookOrderCompactPostingIdentityVerdict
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
def resolve := (search files watch eqs js qs es old new).map fun result =>
  (result.1,decideLinks indices result.2)

theorem resolve105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (xs : List Adjustment) (v : Verdict (Source files))
    (ok : resolve files watch eqs js qs es old new = .ok (xs,v)) :
    describes (fun f => solution files watch eqs js qs es old new f xs) v := by
  cases h : search files watch eqs js qs es old new with
  | error e => simp [resolve,h,Except.map] at ok
  | ok result =>
    obtain ⟨ys,fs⟩ := result
    simp [resolve,h,Except.map] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have eq : (fun f => solution files watch eqs js qs es old new f ys) = (fun f => f ∈ fs) := by
      funext f
      apply propext
      rw [← search105 _ _ _ _ _ _ _ _ cj cq ce,h]
      simp
    rw [eq]
    exact verdict_exact _ (sources_all files js cj) fs

theorem error_excludes (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (err : Damages.Issue String) (h : resolve files watch eqs js qs es old new = .error err)
    (f : Source files → String) (xs : List Adjustment) :
    ¬ solution files watch eqs js qs es old new f xs := by
  intro k
  obtain ⟨fs,e,_⟩ := (search105 _ _ _ _ _ _ _ _ cj cq ce _ _).mpr k
  simp [resolve,e,Except.map] at h

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
