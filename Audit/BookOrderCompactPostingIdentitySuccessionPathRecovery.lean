import Audit.BookOrderCompactPostingIdentitySuccessionPathFilter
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

variable (cut seen : Moment) (f : File P)
def possible (a : Layout P) :=
  (∀ d ∈ f.deeds, stable cut seen d) ∧
  ∃ ds, Arrangement ds (visible cut f) ∧
    Valid f.source seen f.character (initial f.source) ds a

theorem recover (a : Layout P) :
    run cut seen (chronological f) = .ok a ↔ possible cut seen f a := by
  rw [run_exact,explains,visible_sorted,← replay_exact,canonical]
  simp only [chronological,mem_sort,possible]

theorem uniqueLayout (a b : Layout P) (h : possible cut seen f a) (k : possible cut seen f b) :
    a = b := Except.ok.inj (((recover ..).mpr h).symm.trans ((recover ..).mpr k))

theorem filtered_pick (x : Deed P) (xs ys : List (Deed P)) (h : Pick x xs ys) :
    if active cut x then Pick x (xs.filter (active cut)) (ys.filter (active cut))
    else xs.filter (active cut) = ys.filter (active cut) := by
  induction h with
  | here =>
    rw [List.filter_cons]
    split
    · exact .here _
    rfl
  | later y _ ih =>
    rw [List.filter_cons,List.filter_cons]
    cases a : active cut x <;> cases b : active cut y <;>
      simp only [a,b,Bool.false_eq_true,if_false,if_true] at ih ⊢
    · exact ih
    · rw [ih]
    · exact ih
    exact .later _ ih

theorem filtered_order (xs ys : List (Deed P)) (h : Arrangement xs ys) :
    Arrangement (xs.filter (active cut)) (ys.filter (active cut)) := by
  induction h with
  | empty => exact .empty
  | @next x xs ys zs p _ ih =>
    have k := filtered_pick cut _ _ _ p
    rw [List.filter_cons]
    split
    · next a => rw [if_pos a] at k; exact .next k ih
    next a => rw [if_neg a] at k; rw [k]; exact ih

theorem sameOrder (g : File P) (a : Layout P)
    (source : f.source = g.source) (character : f.character = g.character)
    (all : Arrangement f.deeds g.deeds)
    :
    possible cut seen f a ↔ possible cut seen g a := by
  have p : Arrangement (visible cut f) (visible cut g) := filtered_order cut _ _ all
  rw [possible,possible,source,character]
  constructor
  · rintro ⟨v,ds,k,h⟩
    exact ⟨fun d m => v _ ((sameMembers _ _ all d).mpr m),ds,compose _ _ _ k p,h⟩
  rintro ⟨v,ds,k,h⟩
  exact ⟨fun d m => v _ ((sameMembers _ _ all d).mp m),ds,compose _ _ _ k (reverseOrder _ _ p),h⟩

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
