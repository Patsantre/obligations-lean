import Audit.BookOrderCompactPostingIdentitySuccessionPathUnits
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

def insert (x : Deed P) : List (Deed P) → List (Deed P)
  | [] => [x]
  | y :: ys => if (date y).before (date x) then y :: insert x ys else x :: y :: ys

def sort : List (Deed P) → List (Deed P)
  | [] => []
  | x :: xs => insert x (sort xs)

theorem mem_insert (d x : Deed P) (xs : List (Deed P)) :
    d ∈ insert x xs ↔ d = x ∨ d ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    rw [insert]
    split
    · simp [ih,or_left_comm]
    exact List.mem_cons

theorem mem_sort (x : Deed P) (ds : List (Deed P)) : x ∈ sort ds ↔ x ∈ ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [sort,mem_insert,ih,List.mem_cons]

def ordered : List (Deed P) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, (date y).before (date x) = false) ∧ ordered xs

theorem ordered_insert (x : Deed P) (ds : List (Deed P)) (h : ordered ds) :
    ordered (insert x ds) := by
  induction ds with
  | nil => simp [insert,ordered]
  | cons y ys ih =>
    rw [insert]
    split
    · next e =>
        refine ⟨?_,ih h.2⟩
        intro z m
        rcases (mem_insert ..).mp m with rfl|u
        · simp [Surety.Moment.before] at *; omega
        exact h.1 _ u
    next e =>
      refine ⟨?_,h⟩
      intro z m
      have b := Bool.eq_false_iff.mpr e
      rcases List.mem_cons.mp m with rfl|u
      · exact b
      exact transTime b (h.1 _ u)

theorem ordered_sort (ds : List (Deed P)) : ordered (sort ds) := by
  induction ds with
  | nil => trivial
  | cons x xs ih => exact ordered_insert x _ ih

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
