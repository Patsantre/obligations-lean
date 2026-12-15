import Audit.BookOrderCompactPostingIdentitySuccessionPathAreas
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)


variable (reg : Register P) (prior revised : List (Demand P))


local notation "leftBook" => includeAreas reg old prior
local notation "rightBook" => includeAreas reg new revised
local notation "cuts" => checkpoints reg

def together (f : Source files → String) (xs : List Adjustment) :=
  matched files watch eqs js qs es leftBook rightBook reg prior revised cuts f xs

theorem hasBacking (z : Snapshot P) (ds : List (Demand P)) (ss : List (Span P))
    (a : State) (ps : List (Pair P))
    (v : validBook reg (expandedBook (includeAreas reg z ds) ss) ds)
    (t : traced (addClaims (expandedBook (includeAreas reg z ds) ss) ds) a ps) :
    backed reg ds a := by
  obtain ⟨r,e,h⟩ := v
  obtain ⟨s,w,_,_,all,_⟩ := t
  change resultOf z = .ok r at e
  change resultOf z = .ok s at w
  rw [e] at w
  cases w
  refine backing _ _ _ _ _ h ?_
  intro x m
  exact all _ (List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _
    (List.mem_append_of_mem_left _ m)))

theorem common105 (f : Source files → String) (xs : List Adjustment)
    (ok : together files watch eqs js qs es old new reg prior revised f xs) :
    ∃ vs : J → List (Voucher P), (∀ j, realizations (files j) (vs j)) ∧
      (∀ i, check (eqs i) (fun j => answer (vs j)) = true) ∧
      ∃ a b, pinned (returns files f js) watch (point files f) vs a ∧
        pinned (returns files f js) watch (point files f) vs b ∧
        outstandingAll a prior ∧ outstandingAll b revised ∧
        backed reg prior a ∧ backed reg revised b := by
  obtain ⟨x,y,_,_,h⟩ := ok
  obtain ⟨vs,k,g,a,b,_,_,_,_,l,m,c,d,w,z⟩ := witness105 _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨vs,k,g,a,b,l,m,w,z,hasBacking _ _ _ _ _ _ h.1 c,hasBacking _ _ _ _ _ _ h.2.1 d⟩

variable [DecidableEq (Source files)]
def audit := timeline files watch eqs js qs es leftBook rightBook reg prior revised

theorem audit105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, audit files watch eqs js qs es old new reg prior revised = .ok (some (xs,fs)) ∧ f ∈ fs) ↔
      together files watch eqs js qs es old new reg prior revised f xs :=
  timeline105 _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
