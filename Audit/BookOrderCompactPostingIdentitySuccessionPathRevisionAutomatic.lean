import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionMinimal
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

theorem reconstruct (f : Source files → String) (xs : List Adjustment) :
    coherent files watch eqs js qs es old new reg plan prior revised f xs ↔
      declared old new reg plan ∧ covers old new plan ∧
      coherent files watch eqs js qs es old new reg (detect old new) prior revised f xs := by
  constructor
  · rintro ⟨x,y,u,v,h,c⟩
    have d : declared old new reg plan := h.1
    have k : covers old new plan := mandatory (book left prior x) (book right revised y) reg plan files watch eqs js qs es f h
    refine ⟨d,k,?_⟩
    rw [coherent,sameUpdate _ _ _ _ d k]
    exact ⟨x,y,u,v,canonicalLinks (book left prior x) (book right revised y) reg plan files watch eqs js qs es f h,c⟩
  rintro ⟨d,k,t⟩
  rw [coherent,sameUpdate _ _ _ _ d k] at t
  obtain ⟨x,y,u,v,⟨_,⟨g,G⟩,s⟩,c⟩ := t
  refine ⟨x,y,u,v,⟨d,⟨g,?_⟩,?_⟩,c⟩
  · have eq : ∀ c, c ∈ base (book left prior x) (book right revised y) (detect old new) ↔
        c ∈ base (book left prior x) (book right revised y) plan := sameBase old new reg plan d k
    simp only [faithful,inUnion,eq] at G ⊢
    exact G
  exact fun i => (sameBase old new reg plan d k _).mp (s i)

variable [DecidableEq (Source files)]
def automatic :=
  resolve files watch eqs js qs es old new reg (detect old new) prior revised

theorem automatic105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, automatic files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      ∃ changes, coherent files watch eqs js qs es old new reg changes prior revised f xs := by
  rw [automatic,resolve105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨changes,h⟩
  exact ((reconstruct _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
