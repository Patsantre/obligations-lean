import Audit.BookOrderCompactPostingIdentitySuccessionPathPick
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

theorem restore (x : Deed P) (ys zs xs : List (Deed P)) (h : Pick x ys zs)
    (k : Arrangement zs xs) : Arrangement ys (x::xs) := by
  induction h generalizing xs with
  | here => exact .next (.here _) k
  | later y _ ih =>
    cases k with
    | next m n => exact .next (.later x m) (ih _ n)

theorem reverseOrder (xs ys : List (Deed P)) (h : Arrangement xs ys) :
    Arrangement ys xs := by
  induction h with
  | empty => exact .empty
  | next m _ ih => exact restore _ _ _ _ m ih

variable (c : Card P) (seen : Moment) (ch : ClaimTransfer.Character)
theorem backwards (x y : Deed P) (ds : List (Deed P)) (a b : Layout P)
    (v : Valid c seen ch a (x::y::ds) b) (h : (date x).before (date y) = false) :
    ∀ i, inside (scope x) i → ¬inside (scope y) i := by
  cases v with
  | @step _ _ _ _ s p _ rest =>
    cases rest with
    | @step _ _ _ _ t q k _ =>
      intro i u w
      obtain ⟨ds,ps⟩ := recorded _ _ _ _ p
      obtain ⟨dt,pt⟩ := recorded _ _ _ _ q
      rw [← ps] at u
      rw [← pt] at w
      have m := (overlap _ _ _ _ k i u w).2
      have n := k.2.2.2.1
      rw [← ds,← dt] at h
      simp [Surety.Moment.before] at *
      omega

theorem front (d : Deed P) (xs ys : List (Deed P)) (p : Pick d xs ys)
    (a b : Layout P) (h : Valid c seen ch a xs b)
    (first : ∀ x ∈ ys, (date x).before (date d) = false) :
    Valid c seen ch a (d::ys) b := by
  induction p generalizing a with
  | here => exact h
  | later x _ ih =>
    cases h with
    | step proof enabled rest =>
      have v := Valid.step proof enabled (ih _ rest (fun y m => first y (.tail _ m)))
      exact swap _ _ _ _ _ _ _ _ (backwards _ _ _ _ _ _ _ _ v (first x (.head _))) v

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
