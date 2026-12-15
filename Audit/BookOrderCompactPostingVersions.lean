import Audit.BookOrderCompactPostingLedger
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

variable {K : Type} (versions : K → List Stamp) (ks : List K)
local notation "rs" => returns files identify js
local notation "points" => point files identify
local notation "supp" => (fun k => combined files identify (versions k))

abbrev Tests := (k : K) × Query rs Q ((Source files × Bool) ⊕ Member (versions k)) R

def used (q : Tests (Q := Q) (R := R) files identify js versions) :=
  reads rs watch eqs q.2
def passes (q : Tests (Q := Q) (R := R) files identify js versions) :=
  testPin rs watch (supp q.1) eqs q.2

theorem locality : supported
    (fun q g => passes files identify watch eqs js versions q g = true)
    (used files identify watch eqs js versions) := by
  intro q
  exact pinLocal rs watch (supp q.1) eqs q.2

def queries (k : K) : List (Tests (Q := Q) (R := R) files identify js versions) :=
  (tests (tags rs (qs.map Sum.inl ++ (allStamps files js (versions k)).map Sum.inr)) es).map
    (fun q => ⟨k,q⟩)

theorem completeQueries (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (ck : ∀ k, k ∈ ks) (q : Tests (Q := Q) (R := R) files identify js versions) :
    q ∈ ks.bind (queries files identify js qs es versions) := by
  rcases q with ⟨k,q⟩
  apply (Consistency.Composition.member_bind ..).mpr
  refine ⟨k,ck k,List.mem_map.mpr ⟨q,coversTests _ _ (tagCover _ _ ?_) ce q,rfl⟩⟩
  rintro (x|x)
  · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (cq x))
  apply List.mem_append_of_mem_right
  apply List.mem_map_of_mem
  cases x with
  | inl p => exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (stamps_all _ _ cj p))
  | inr p => exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ (memberAll _ p))

end Posting
end History
end Obligations.Audit.FiniteConsistency
