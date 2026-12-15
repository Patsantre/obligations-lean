import Audit.BookOrderCompactPostingIdentitySuccessionPathSort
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

inductive Pick (d : Deed P) : List (Deed P) → List (Deed P) → Prop where
  | here (xs) : Pick d (d::xs) xs
  | later (x) {xs ys} : Pick d xs ys → Pick d (x::xs) (x::ys)

inductive Arrangement : List (Deed P) → List (Deed P) → Prop where
  | empty : Arrangement [] []
  | next {x xs ys zs} : Pick x ys zs → Arrangement xs zs → Arrangement (x::xs) ys

theorem inserted (x : Deed P) (xs : List (Deed P)) : Pick x (insert x xs) xs := by
  induction xs with
  | nil => exact .here _
  | cons y ys ih =>
    rw [insert]
    split
    · exact .later y ih
    exact .here _

theorem permutation (xs : List (Deed P)) : Arrangement xs (sort xs) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih => exact .next (inserted _ _) ih

theorem picked (d : Deed P) (xs ys : List (Deed P)) (h : Pick d xs ys) (x : Deed P) :
    x ∈ xs ↔ x = d ∨ x ∈ ys := by
  induction h with
  | here => exact List.mem_cons
  | later _ _ ih => simp [ih,or_left_comm]

theorem sameMembers (xs ys : List (Deed P)) (h : Arrangement xs ys) (x : Deed P) :
    x ∈ xs ↔ x ∈ ys := by
  induction h with
  | empty => rfl
  | next k _ ih => rw [picked _ _ _ k,List.mem_cons,ih]


end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
