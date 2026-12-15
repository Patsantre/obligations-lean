import Audit.BookOrderCompactPostingIdentitySafety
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

inductive Gap where
  | collision
  | missing
  | disagreement
  deriving DecidableEq

def diagnoseIndex (cs : List (Card P)) (ts : List (Target P)) (ds : List DebtId) :
    Option Gap :=
  if !checkIndex cs [] [] then some .collision
  else if !checkIndex cs [] (ts.map code ++ ds) then some .missing
  else if !checkIndex cs ts ds then some .disagreement
  else none

def unambiguous (cs : List (Card P)) :=
  ∀ c ∈ cs, ∀ d ∈ cs, code c.target = code d.target → c = d

theorem singleCards (cs : List (Card P)) :
    checkIndex cs [] [] = true ↔ unambiguous cs := by
  rw [index_exact]
  constructor
  · intro h c m d n e
    have same := h.1 c m
    rw [e,h.1 d n] at same
    exact (Option.some.inj same).symm
  intro h
  refine ⟨?_,by simp,by simp,found cs⟩
  intro c m
  obtain ⟨d,k⟩ := present cs c m
  obtain ⟨u,v⟩ := found _ _ _ k
  exact k.trans (congrArg some (h d u c m v))

def complete (cs : List (Card P)) (ds : List DebtId) :=
  ∀ d ∈ ds, ∃ c ∈ cs, code c.target = d

theorem allFound (cs : List (Card P)) (ds : List DebtId) :
    checkIndex cs [] ds = true ↔ unambiguous cs ∧ complete cs ds := by
  rw [← singleCards,index_exact,index_exact]
  constructor
  · intro h
    refine ⟨⟨h.1,h.2.1,by simp,h.2.2.2⟩,?_⟩
    intro d m
    have k := h.2.2.1 d m
    cases e : lookup cs d with
    | none => rw [e] at k; contradiction
    | some c => exact ⟨c,found _ _ _ e⟩
  rintro ⟨h,w⟩
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  intro d m
  obtain ⟨c,k,rfl⟩ := w d m
  rw [h.1 c k]
  rfl

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
