import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionStage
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

def book (s : Snapshot P) (xs : List (Demand P)) (ss : List (Span P)) :=
  addClaims (expandedBook s ss) xs

def coherent (f : Source files → String) (xs : List Adjustment) :=
  ∃ x y, staged leftReg left prior x ∧ staged rightReg right revised y ∧
    solution files watch eqs js qs es (book left prior x) (book right revised y) reg plan f xs

theorem common105 (f : Source files → String) (xs : List Adjustment)
    (ok : coherent files watch eqs js qs es old new reg plan prior revised f xs) :
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∃ a b, pinned (returns files f js) watch (point files f) vs a ∧
        pinned (returns files f js) watch (point files f) vs b ∧
        outstandingAll a prior ∧ outstandingAll b revised ∧
        backed leftReg prior a ∧ backed rightReg revised b := by
  obtain ⟨x,y,⟨_,u⟩,⟨_,v⟩,_,r,s,_,_,_,_,_,vs,p,t,⟨a,l,c⟩,⟨b,m,d⟩⟩ := ok
  exact ⟨vs,p,t,a,b,l,m,(fun q w => protectedClaim _ _ _ _ u w a _ c),
    (fun q w => protectedClaim _ _ _ _ v w b _ d),
    hasBacking _ _ _ _ _ _ u c,hasBacking _ _ _ _ _ _ v d⟩

variable [DecidableEq (Source files)]
def resolve :=
  withStage (stage leftReg left prior) fun x =>
  withStage (stage rightReg right revised) fun y =>
    ((search files watch eqs js qs es (book left prior x) (book right revised y) reg plan).mapError
      Issue.ledger).map some

theorem resolve105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, resolve files watch eqs js qs es old new reg plan prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      coherent files watch eqs js qs es old new reg plan prior revised f xs := by
  simp only [resolve,with_exact,stage_exact,coherent]
  constructor
  · rintro ⟨fs,⟨x,u,y,v,w⟩,m⟩
    refine ⟨x,y,u,v,(search105 _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mp ⟨fs,?_,m⟩⟩
    cases h : search files watch eqs js qs es (book left prior x) (book right revised y) reg plan <;>
      simp [h,Except.map,Except.mapError] at w
    exact congrArg Except.ok w
  rintro ⟨x,y,u,v,h⟩
  obtain ⟨fs,k,m⟩ := (search105 _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mpr h
  exact ⟨fs,⟨x,u,y,v,by rw [k]; rfl⟩,m⟩

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
