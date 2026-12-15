import Audit.BookOrderCompactPostingIdentitySuccessionPathCanonical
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

variable (cut : Moment)
def active (d : Deed P) := !cut.before (date d)

theorem noneActive (ds : List (Deed P)) (h : ∀ d ∈ ds, active cut d = false) :
    ds.filter (active cut) = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forall_mem_cons] at h
    simp [h.1,ih h.2]

theorem filtered_insert (x : Deed P) (xs : List (Deed P)) (ord : ordered xs) :
    (insert x xs).filter (active cut) =
      if active cut x then insert x (xs.filter (active cut)) else xs.filter (active cut) := by
  induction xs with
  | nil => simp only [insert,List.filter_cons,List.filter_nil]
  | cons y ys ih =>
    have ih := ih ord.2
    rw [insert]
    split
    · next h =>
        rw [List.filter_cons,ih,List.filter_cons]
        by_cases k : active cut x = true
        · have u : active cut y = true := by
            simp [active,Surety.Moment.before] at *
            omega
          simp [u,k,insert,h]
        simp [k]
    rw [List.filter_cons]
    split
    · next h =>
        rw [List.filter_cons]
        split
        · next e =>
            rw [insert]
            split
            · contradiction
            rfl
        next e =>
          have z : ys.filter (active cut) = [] := by
            apply noneActive
            intro d m
            have v := ord.1 d m
            simp [active,Surety.Moment.before] at *
            omega
          rw [z]
          rfl
    rfl

theorem filtered_sort (ds : List (Deed P)) :
    (sort ds).filter (active cut) = sort (ds.filter (active cut)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [sort,filtered_insert _ _ _ (ordered_sort ds),ih,List.filter_cons]
    split <;> rfl

def chronological (f : File P) := {f with deeds := sort f.deeds}

theorem visible_sorted (f : File P) : visible cut (chronological f) = sort (visible cut f) :=
  filtered_sort cut f.deeds

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
