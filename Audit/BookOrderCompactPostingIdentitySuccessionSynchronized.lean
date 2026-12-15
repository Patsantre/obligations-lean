import Audit.BookOrderCompactPostingIdentitySuccessionCompare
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

local notation "cuts" => calendar reg old new

def synchronized (f : Source files → String) (xs : List Adjustment) :=
  matched files watch eqs js qs es old new reg prior revised cuts f xs ∧
  synchronizedAt reg old (cuts prior) ∧ synchronizedAt reg new (cuts revised)

theorem sameHistory (f : Source files → String) (xs : List Adjustment)
    (ok : synchronized files watch eqs js qs es old new reg prior revised f xs) :
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∃ a b, pinned (returns files f js) watch (point files f) vs a ∧
        pinned (returns files f js) watch (point files f) vs b ∧
        outstandingAll a prior ∧ outstandingAll b revised ∧
        corresponds reg old (cuts prior) a ∧ corresponds reg new (cuts revised) b := by
  obtain ⟨⟨x,y,u,v,h⟩,p,q⟩ := ok
  obtain ⟨vs,k,g,a,b,_,_,_,_,l,m,c,d,w,z⟩ := witness105 _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨vs,k,g,a,b,l,m,w,z,synced _ _ _ _ u p _ _ _ c,synced _ _ _ _ v q _ _ _ d⟩

variable [DecidableEq (Source files)]
def compareBooks : Except Issue (Option (List Adjustment × List (Source files → String))) := do
  let result ← searchAt files watch eqs js qs es old new reg prior revised cuts
  if verifyAll reg old (cuts prior) && verifyAll reg new (cuts revised)
    then return result else return none

theorem synchronized105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, compareBooks files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      synchronized files watch eqs js qs es old new reg prior revised f xs := by
  rw [synchronized,← at105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce,← verifyAll_exact,← verifyAll_exact]
  cases a : verifyAll reg old (cuts prior) <;> cases b : verifyAll reg new (cuts revised) <;>
    cases h : searchAt files watch eqs js qs es old new reg prior revised cuts <;>
    simp [compareBooks,h,a,b,bind,Except.bind,pure,Except.pure]

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
