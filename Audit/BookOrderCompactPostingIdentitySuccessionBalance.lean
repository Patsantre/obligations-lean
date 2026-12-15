import Audit.BookOrderCompactPostingIdentitySuccessionFull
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
variable (points : List (Demand P) → List (Demand P))

def reconciles (z : Snapshot P) (xs : List (Demand P)) (a : State) :=
  outstandingAll a xs ∧ settled reg z a (points xs) ∧
  ∀ d t n, volume xs d t n + amount a d t ⟨0,n⟩ ≤ n

theorem balance105 (f : Source files → String) (xs : List Adjustment)
    (ok : matched files watch eqs js qs es old new reg prior revised points f xs) :
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∃ a b, pinned (returns files f js) watch (point files f) vs a ∧
        pinned (returns files f js) watch (point files f) vs b ∧
        reconciles reg points old prior a ∧ reconciles reg points new revised b := by
  obtain ⟨x,y,u,v,h⟩ := ok
  obtain ⟨vs,k,g,a,b,_,_,_,_,l,m,c,d,w,z⟩ := witness105 _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨vs,k,g,a,b,l,m,⟨w,reflected _ _ _ _ _ _ u c,fun d t => ceiling _ d t _ w⟩,
    z,reflected _ _ _ _ _ _ v d,fun d t => ceiling _ d t _ z⟩

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
