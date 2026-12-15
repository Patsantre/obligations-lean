import Audit.BookOrderCompactPostingVersions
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

def batch := inspectReturns rs &&
  inspect files (used files identify watch eqs js versions)
    (passes files identify watch eqs js versions) js (ks.bind (queries files identify js qs es versions))

def fixed (vs : J → List (Voucher P)) (ss : List Stamp) :=
  ∃ a, pinned rs watch points vs a ∧ confirmed a ss

theorem batch105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (ck : ∀ k, k ∈ ks) (start : K) :
    batch files identify watch eqs js qs es versions ks = true ↔
      sound rs ∧ ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
        (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
        ∀ k, fixed files identify watch js vs (versions k) := by
  rw [batch,Bool.and_eq_true,inspectReturns_exact,
    inspect105 _ _ _ (locality files identify watch eqs js versions)]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨vs,h,g⟩
    have all := fun q => g q (completeQueries files identify js qs es versions ks cj cq ce ck q)
    refine ⟨vs,fun j => h j (List.mem_append_of_mem_left _ (cj j)),
      fun i => all ⟨start,.inr i⟩,?_⟩
    intro k
    have pin : ∃ a, pinned rs watch (supp k) vs a := by
      apply (pinned_iff ..).mpr
      exact fun q r => (compare_exact ..).mp (all ⟨k,.inl (q,r)⟩)
    obtain ⟨a,p,u⟩ := pin
    exact ⟨a,⟨p,fun x => u (.inl x)⟩,fun s m => u (.inr ⟨s,m⟩)⟩
  rintro ⟨vs,h,g,t⟩
  refine ⟨vs,fun j _ => h j,?_⟩
  rintro ⟨k,(p|i)⟩ _
  · obtain ⟨a,⟨u,v⟩,w⟩ := t k
    have pin : ∃ a, pinned rs watch (supp k) vs a := by
      refine ⟨a,u,?_⟩
      rintro (x|x)
      · exact v x
      exact w _ x.property
    exact (compare_exact ..).mpr ((pinned_iff ..).mp pin p.1 p.2)
  exact g i

end Posting
end History
end Obligations.Audit.FiniteConsistency
