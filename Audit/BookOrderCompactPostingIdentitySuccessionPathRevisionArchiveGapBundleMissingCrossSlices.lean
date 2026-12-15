import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossCompact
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

variable {I : Type}

def members : (xs : List I) → List {i // i ∈ xs}
  | [] => []
  | i :: xs => ⟨i,.head _⟩ :: (members xs).map fun x => ⟨x.val,.tail _ x.property⟩

theorem members_all (xs : List I) (x : {i // i ∈ xs}) : x ∈ members xs := by
  induction xs with
  | nil => cases x.property
  | cons i xs ih =>
    obtain ⟨j,h⟩ := x
    rw [members,List.mem_cons]
    rcases List.mem_cons.mp h with rfl|u
    · exact .inl rfl
    exact .inr (List.mem_map.mpr ⟨⟨j,u⟩,ih _,rfl⟩)

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (cs : I → Packet P) (ids : List I) (start : I)
variable [DecidableEq (Source files)]


def passesSlice : List I → Bool
  | [] => true
  | i :: xs => !(search files watch eqs js qs es (subset cs (i :: xs)) (members (i :: xs))
      ⟨i,.head _⟩).isEmpty

theorem slice105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (xs : List I) (ne : xs ≠ []) :
    passesSlice files watch eqs js qs es cs xs = true ↔ feasible files watch eqs js qs es cs xs := by
  cases xs with
  | nil => contradiction
  | cons i xs =>
    simp only [feasible,← search105 files watch eqs js qs es (subset cs (i::xs))
      (members (i::xs)) ⟨i,.head _⟩ cj cq ce (members_all _),passesSlice]
    cases search files watch eqs js qs es (subset cs (i :: xs)) (members (i :: xs)) ⟨i,.head _⟩ with
    | nil => simp [List.isEmpty]
    | cons f fs =>
      constructor
      · exact fun _ => ⟨f,.head _⟩
      exact fun _ => rfl

theorem finiteCriterion (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    (∃ f, joint files watch eqs js qs es cs f) ↔
      ∀ xs : List I, xs.length ≤ limit files watch eqs js qs es cs start →
        passesSlice files watch eqs js qs es cs xs = true := by
  rw [compact105 _ _ _ _ _ _ _ start cj cq ce]
  constructor
  · intro test xs k
    by_cases ne : xs = []
    · subst xs; rfl
    exact (slice105 _ _ _ _ _ _ _ cj cq ce xs ne).mpr (test xs ne k)
  intro test xs ne k
  exact (slice105 _ _ _ _ _ _ _ cj cq ce xs ne).mp (test xs k)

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
