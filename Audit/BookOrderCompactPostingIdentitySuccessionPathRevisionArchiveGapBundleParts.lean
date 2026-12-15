import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleCells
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

structure Evidence where
  quantity : Option Nat := none
  required : List Nat := []
  excluded : List Nat := []
  futureLimit : Option Nat := none

variable (e : Evidence) (xs : List Portion)
def consistent :=
  (0 < xs.length ∧ (e.quantity = none ∨ e.quantity = some xs.length)) ∧
  (∀ i ∈ e.required, selectedUnit xs i = true) ∧
  (∀ i ∈ e.excluded, selectedUnit xs i = false)

def checkParts :=
  decide (0 < xs.length ∧ (e.quantity = none ∨ e.quantity = some xs.length)) &&
    (e.required.all (selectedUnit xs) && e.excluded.all fun i => !selectedUnit xs i)

theorem check_exact : checkParts e xs = true ↔ consistent e xs := by
  simp [checkParts,consistent,List.all_eq_true]

def canonicalSet (xs : List Portion) := ∃ n f, xs = Distribution.cells f n

def choices (n : Nat) :=
  ((lengths n e.quantity).bind (Distribution.pick n)).filter (checkParts e)

theorem choices_exact (n : Nat) :
    xs ∈ choices e n ↔ canonicalSet xs ∧ consistent e xs ∧ ∀ x ∈ xs, x.hi ≤ n := by
  rw [choices,List.mem_filter,check_exact,Consistency.Composition.member_bind]
  constructor
  · rintro ⟨⟨k,_,m⟩,h⟩
    obtain ⟨_,f,rfl⟩ := picked _ _ _ m
    refine ⟨⟨n,f,rfl⟩,h,?_⟩
    intro x u
    obtain ⟨i,le,_,rfl⟩ := (Distribution.cell_mem ..).mp u
    exact le
  rintro ⟨⟨k,f,v⟩,h,b⟩
  have w := canonicalCells _ _ _ v n b
  refine ⟨⟨xs.length,?_,?_⟩,h⟩
  · rcases h.1.2 with a|a
    · rw [a,lengths,through_exact]
      calc
        xs.length = (Distribution.cells (selectedUnit xs) n).length := congrArg List.length w
        _ = _ := length_cells ..
        _ ≤ _ := (Distribution.counted _ _).1
    simp [a,lengths]
  have u := (Distribution.counted (selectedUnit xs) n).2.1
  rw [← length_cells,← w] at u
  exact u

theorem noDoubleCount (h : canonicalSet xs) (cap : Nat) (b : ∀ x ∈ xs, x.hi ≤ cap) :
    Distribution.count (selectedUnit xs) cap = xs.length := by
  obtain ⟨k,f,v⟩ := h
  rw [← length_cells,← canonicalCells _ _ _ v cap b]

theorem nonoverlap (h : canonicalSet xs) (x y : Portion) (u : x ∈ xs) (v : y ∈ xs)
    (i : Nat) (a : inside x i) (b : inside y i) : x = y := by
  obtain ⟨n,f,rfl⟩ := h
  obtain ⟨p,_,_,rfl⟩ := (Distribution.cell_mem ..).mp u
  obtain ⟨q,_,_,rfl⟩ := (Distribution.cell_mem ..).mp v
  change p ≤ i ∧ i < p+1 at a
  change q ≤ i ∧ i < q+1 at b
  rw [show p = q by omega]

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
