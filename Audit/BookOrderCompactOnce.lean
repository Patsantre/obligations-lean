import Audit.BookOrderCompactNetwork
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

variable [DecidableEq J] {R : Type} (watch : Q → Entry J)
  (eqs : R → Equation J) (files : J → Dossier P B)

def tests (qs : List Q) (rs : List R) : List (Task Q R) :=
  (qs.bind fun q => qs.map fun r => Sum.inl (q,r)) ++ rs.map Sum.inr

theorem coversTests (qs : List Q) (rs : List R)
    (cq : ∀ q, q ∈ qs) (cr : ∀ r, r ∈ rs) (x : Task Q R) : x ∈ tests qs rs := by
  cases x with
  | inl p =>
    apply List.mem_append_of_mem_left
    exact (Consistency.Composition.member_bind ..).mpr
      ⟨p.1,cq _,List.mem_map.mpr ⟨p.2,cq _,rfl⟩⟩
  | inr r => exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ (cr r))

def once (js : List J) (qs : List Q) (rs : List R) :=
  inspect files (inputs watch eqs) (test watch eqs) js (tests qs rs)

theorem once105 (js : List J) (qs : List Q) (rs : List R)
    (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (cr : ∀ r, r ∈ rs) :
    once watch eqs files js qs rs = true ↔ network watch eqs files := by
  constructor
  · intro ok
    obtain ⟨vs,h,k⟩ := (inspect105 _ _ _ (locality watch eqs) js (tests qs rs)).mp ok
    rw [network105,← all105 _ _ _ (locality watch eqs)]
    exact ⟨vs,fun j => h j (List.mem_append_of_mem_left _ (cj j)),
      fun x => k x (coversTests qs rs cq cr x)⟩
  exact fun h => (network105 ..).mp h js (tests qs rs)

end History
end Obligations.Audit.FiniteConsistency
