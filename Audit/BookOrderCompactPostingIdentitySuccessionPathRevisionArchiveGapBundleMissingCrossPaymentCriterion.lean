import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPaymentBound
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
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross

namespace Family
open RecordBook
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable {I : Type} (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]

variable {K : Type} (key : I × Bool → K)

variable [DecidableEq K]
def reconcileSlice : List I → Bool
  | [] => true
  | i :: xs => !(reconcile files watch eqs js qs es (subset cs (i :: xs)) (members (i :: xs))
      ⟨i,.head _⟩ (subKey key (i :: xs))).isEmpty

theorem reconcileSlice105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (xs : List I) (ne : xs ≠ []) :
    reconcileSlice files watch eqs js qs es cs key xs = true ↔
      possibleSlice files watch eqs js qs es cs key xs := by
  cases xs with
  | nil => contradiction
  | cons i xs =>
    simp only [possibleSlice,unified,← reconcile105 files watch eqs js qs es (subset cs (i::xs))
      (members (i::xs)) ⟨i,.head _⟩ (subKey key (i::xs)) cj cq ce (members_all _),reconcileSlice]
    cases reconcile files watch eqs js qs es (subset cs (i :: xs)) (members (i :: xs))
        ⟨i,.head _⟩ (subKey key (i::xs)) with
    | nil => simp [List.isEmpty]
    | cons f fs =>
      constructor
      · exact fun _ => ⟨f,.head _⟩
      exact fun _ => rfl

theorem paymentCriterion (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    (∃ f, unified files watch eqs js qs es cs key f) ↔
      ∀ xs : List I, xs.length ≤ paymentLimit files watch eqs js qs es cs start →
        reconcileSlice files watch eqs js qs es cs key xs = true := by
  rw [paymentCompact _ _ _ _ _ _ _ start key cj cq ce]
  constructor
  · intro test xs k
    by_cases ne : xs = []
    · subst xs; rfl
    exact (reconcileSlice105 _ _ _ _ _ _ _ _ cj cq ce xs ne).mpr (test xs ne k)
  intro test xs ne k
  exact (reconcileSlice105 _ _ _ _ _ _ _ _ cj cq ce xs ne).mp (test xs k)

theorem paymentConflict (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (bad : ¬∃ f, unified files watch eqs js qs es cs key f) :
    ∃ xs : List I, xs ≠ [] ∧ xs.length ≤ paymentLimit files watch eqs js qs es cs start ∧
      reconcileSlice files watch eqs js qs es cs key xs = false := by
  obtain ⟨xs,h⟩ := Classical.not_forall.mp (mt (paymentCriterion _ _ _ _ _ _ _ start key cj cq ce).mpr bad)
  by_cases k : xs.length ≤ paymentLimit files watch eqs js qs es cs start
  · have no := fun v => h (fun _ => v)
    exact ⟨xs,by intro e; subst xs; exact no rfl,k,Bool.eq_false_iff.mpr no⟩
  exact False.elim (h fun v => False.elim (k v))

end Family
end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
