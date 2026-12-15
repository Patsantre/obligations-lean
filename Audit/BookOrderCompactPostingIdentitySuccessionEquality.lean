import Audit.BookOrderCompactPostingIdentitySuccessionCalendar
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

def required (v : Frame P) (i : Nat) := if (v.parties i).isSome then 1 else 0

def sameCells (r : Setoff.Result P) (v : Frame P) (t : Moment) :=
  ∀ p ∈ cells (whole v.source t) v.source.face, outstanding r p = .ok (required v p.unit)

def equalCells (r : Setoff.Result P) (v : Frame P) (t : Moment) :=
  (cells (whole v.source t) v.source.face).all fun p =>
    match outstanding r p with
    | .error _ => false
    | .ok n => decide (n = required v p.unit)

theorem cells_exact (r : Setoff.Result P) (v : Frame P) (t : Moment) :
    equalCells r v t = true ↔ sameCells r v t := by
  rw [equalCells,List.all_eq_true,sameCells]
  refine forall_congr' (fun p => forall_congr' (fun _ => ?_))
  cases _h : outstanding r p <;> simp

theorem identical (a : State) (r : Setoff.Result P) (v : Frame P) (t : Moment)
    (ok : sameCells r v t) (h : accountsFor r a (whole v.source t))
    (i : Nat) (m : i < v.source.face) :
    a (code v.source.target) t i ↔ v.parties i = none := by
  obtain ⟨p,u,rfl⟩ := (units (whole v.source t) v.source.face i).mpr (by simp [whole,m])
  obtain ⟨x,e,k⟩ := h.1 p u
  rw [ok _ u] at e
  cases e
  have b := (single r a p _ (ok _ u)).mpr k
  have w := location _ _ _ u
  have member := b p.unit (Nat.le_refl _) (Nat.lt_succ_self _)
  change a (code p.target) p.cut p.unit ↔ (required v p.unit == 0) = true at member
  rw [w.1,w.2] at member
  simp only [whole] at member
  rw [member]
  cases e : v.parties p.unit <;> simp [required,e]

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
