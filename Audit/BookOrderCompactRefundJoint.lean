import Audit.BookOrderCompactRefundPins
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
namespace Refunds
variable {S R : Type} (rs : List Refund) (watch : Q → Entry J)
  (pins : S → Stamp) (eqs : R → Equation J) (files : J → Dossier P B)

def joint := sound rs ∧ ∃ vs : J → List (Voucher P),
  (∀ j, realizations (files j) (vs j)) ∧ (∃ a, pinned rs watch pins vs a) ∧
  ∀ r, check (eqs r) (fun j => answer (vs j)) = true

theorem joint_iff : joint rs watch pins eqs files ↔ sound rs ∧
    unified files (fun p g => testPin rs watch pins eqs p g = true) := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨vs,k,h,g⟩
    refine ⟨vs,k,?_⟩
    rintro (p|r)
    · exact (compare_exact ..).mpr ((pinned_iff ..).mp h p.1 p.2)
    exact g r
  rintro ⟨vs,k,h⟩
  refine ⟨vs,k,(pinned_iff ..).mpr ?_,fun r => h (.inr r)⟩
  intro q r
  exact (compare_exact rs (entryFor rs (expanded watch pins))
    (reports (reports (fun j => answer (vs j)))) q r).mp (h (.inl (q,r)))

variable [DecidableEq J]
def trySet (ids : List J) (ts : List (Query rs Q S R)) :=
  inspectReturns rs && inspect files (reads rs watch eqs) (testPin rs watch pins eqs) ids ts

theorem joint105 : joint rs watch pins eqs files ↔
    ∀ ids ts, trySet rs watch pins eqs files ids ts = true := by
  rw [joint_iff,all105 _ _ _ (pinLocal rs watch pins eqs)]
  simp only [trySet,Bool.and_eq_true,inspectReturns_exact]
  exact ⟨fun h i t => ⟨h.1,h.2 i t⟩,fun h => ⟨(h [] []).1,fun i t => (h i t).2⟩⟩

def entire (ids : List J) (qs : List Q) (ss : List S) (es : List R) :=
  trySet rs watch pins eqs files ids
    (tests (tags rs (qs.map Sum.inl ++ ss.map Sum.inr)) es)

theorem entire105 (ids : List J) (qs : List Q) (ss : List S) (es : List R)
    (cj : ∀ j, j ∈ ids) (cq : ∀ q, q ∈ qs) (cs : ∀ s, s ∈ ss) (ce : ∀ r, r ∈ es) :
    entire rs watch pins eqs files ids qs ss es = true ↔ joint rs watch pins eqs files := by
  let all : List (Q ⊕ S) := qs.map Sum.inl ++ ss.map Sum.inr
  have cover (x : Q ⊕ S) : x ∈ all := by
    cases x with
    | inl q => exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ (cq q))
    | inr s => exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ (cs s))
  constructor
  · intro h
    obtain ⟨ok,run⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨vs,k,g⟩ := (inspect105 _ _ _ (pinLocal rs watch pins eqs) ids (tests (tags rs all) es)).mp run
    exact (joint_iff ..).mpr ⟨(inspectReturns_exact ..).mp ok,vs,
      fun j => k j (List.mem_append_of_mem_left _ (cj j)),
      fun x => g x (coversTests _ _ (tagCover _ _ cover) ce x)⟩
  exact fun h => (joint105 ..).mp h ids (tests (tags rs all) es)

end Refunds
end History
end Obligations.Audit.FiniteConsistency
