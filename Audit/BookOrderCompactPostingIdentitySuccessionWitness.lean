import Audit.BookOrderCompactPostingIdentitySuccessionJoint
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)


variable (reg : Register P) (prior revised : List (Demand P))
local notation "first" => addClaims old prior
local notation "second" => addClaims new revised

def outstandingAll (a : State) (qs : List (Demand P)) :=
  ∀ q ∈ qs, ∀ i, within q i → ¬a (address q) q.span.cut i

theorem witness105 (f : Source files → String) (xs : List Adjustment)
    (ok : compatibleClaims files watch eqs js qs es old new reg prior revised f xs) :
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∃ a b r s, resultOf old = .ok r ∧ resultOf new = .ok s ∧
        pinned (returns files f js) watch (point files f) vs a ∧
        pinned (returns files f js) watch (point files f) vs b ∧
        traced first a (overlapParts r s) ∧ traced second b (overlapParts r s) ∧
        outstandingAll a prior ∧ outstandingAll b revised := by
  obtain ⟨u,v,_,r,s,h,k,_,_,_,vs,p,t,⟨a,y,l⟩,⟨b,z,m⟩⟩ := ok
  exact ⟨vs,p,t,a,b,r,s,h,k,y,z,l,m,
    fun q w => protectedClaim _ _ _ _ u w a _ l,
    fun q w => protectedClaim _ _ _ _ v w b _ m⟩

theorem onePosition (claims : List (Demand P)) (h : validBook reg old claims)
    (q p : Demand P) (u : q ∈ claims) (v : p ∈ claims)
    (id : address q = address p) (cut : q.span.cut = p.span.cut)
    (i : Nat) (a : within q i) (b : within p i) :
    q.roles = p.roles ∧ q.span.target = p.span.target := by
  obtain ⟨r,_,ok⟩ := h
  exact unique_roles _ _ _ _ _ _ _ (ok q u) (ok p v) id cut rfl i a b

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
