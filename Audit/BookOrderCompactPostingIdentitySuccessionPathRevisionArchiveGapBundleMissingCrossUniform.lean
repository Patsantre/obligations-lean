import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossRound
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


namespace RecordBook
variable {I : Type} (ed : I → Edition P) (ids : List I)

instance : DecidableEq (Slot P) := fun a b => by
  cases a; cases b
  simp only [Slot.mk.injEq]
  infer_instance

def checkPoint (x : Coordinate) :=
  let slots := candidatesAt ed ids x
  slots.all fun a => slots.all fun b => decide (a = b)

def uniform := (grid ed ids).all (checkPoint ed ids)

def exactRecord (table : Coordinate → Option (Slot P)) :=
  ∀ x s, table x = some s ↔ emitted ed x s

theorem singleRecord (all : ∀ i, i ∈ ids) (ok : uniform ed ids = true)
    (x : Coordinate) (s t : Slot P) (u : emitted ed x s) (v : emitted ed x t) : s = t := by
  have mem : x.debt ∈ keys ed ids := by
    obtain ⟨i,c,h,_⟩ := u
    exact (Consistency.Composition.member_bind ..).mpr
      ⟨i,all i,List.mem_map.mpr ⟨c,h.1.1,h.1.2⟩⟩
  obtain ⟨y,m,w⟩ := reducePoint _ _ _ all mem
  have a := (candidates_exact _ _ _ all s).mpr (w _ u)
  have b := (candidates_exact _ _ _ all t).mpr (w _ v)
  have test := List.all_eq_true.mp ok y m
  unfold checkPoint at test
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test s a) t b)

theorem uniform_exact (all : ∀ i, i ∈ ids) :
    uniform ed ids = true ↔ ∃ table, exactRecord ed table := by
  constructor
  · intro ok
    refine ⟨lookupAt ed ids,?_⟩
    intro x s
    unfold lookupAt
    cases h : candidatesAt ed ids x with
    | nil => rw [← candidates_exact _ _ _ all,h]; simp
    | cons y ys =>
      have m := (candidates_exact _ _ _ all y).mp (by rw [h]; exact .head _)
      constructor
      · intro e; cases e; exact m
      exact fun k => congrArg some (singleRecord _ _ all ok x y s m k)
  rintro ⟨table,law⟩
  simp only [uniform,List.all_eq_true,checkPoint,decide_eq_true_eq,candidates_exact _ _ _ all]
  intro x _ a u b v
  exact Option.some.inj (((law x a).mpr u).symm.trans ((law x b).mpr v))

end RecordBook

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
