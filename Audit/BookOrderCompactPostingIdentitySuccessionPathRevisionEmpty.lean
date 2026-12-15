import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionPositions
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)
variable (prior revised : List (Demand P))
local notation "leftReg" => normalize reg
local notation "rightReg" => normalize (update reg plan)
local notation "left" => includeAreas leftReg old prior
local notation "right" => includeAreas rightReg new revised

theorem original : update reg [] = reg := by
  funext d
  cases h : reg d with
  | none => simp [update,h]
  | some m => cases m <;> simp [update,h,amountFor]

theorem unchanged : base old new [] = obligations old ++ obligations new := by
  unfold base
  congr 1
  induction obligations new with
  | nil => rfl
  | cons c cs ih => rw [List.filter_cons,ih,if_pos (by rfl)]

theorem links_original (f : Source files → String) :
    linked files watch eqs js qs es old new reg [] f ↔
      supportedBy files watch eqs js qs es old new f := by
  rw [linked,unchanged]
  constructor
  · exact fun h => h.2
  intro h
  refine ⟨⟨by simp,?_⟩,h⟩
  rw [← exists_index,singleCards]
  have k := ((index_conditions ..).mp ((exists_index ..).mpr h.1)).1
  intro c u d v e
  exact k c (List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ u))
    d (List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ v)) e

theorem coherent_original (f : Source files → String) (xs : List Adjustment) :
    coherent files watch eqs js qs es old new reg [] prior revised f xs ↔
    together files watch eqs js qs es old new (normalize reg) prior revised f xs := by
  simp only [coherent,original,staged,solution,links_original,together,matched,compatibleClaims,
    IdentityCheck.solution,book]
  constructor
  · rintro ⟨x,y,⟨a,u⟩,⟨b,v⟩,w⟩
    exact ⟨x,y,a,b,u,v,w⟩
  rintro ⟨x,y,a,b,u,v,w⟩
  exact ⟨x,y,⟨a,u⟩,⟨b,v⟩,w⟩

variable [DecidableEq (Source files)]
theorem original105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, resolve files watch eqs js qs es old new reg [] prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
    (∃ fs, Path.resolve files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) := by
  rw [resolve105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce,coherent_original,
    Path.resolve105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce]

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
