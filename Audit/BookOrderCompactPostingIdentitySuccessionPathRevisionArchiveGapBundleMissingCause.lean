import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingReport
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
namespace Missing

inductive Side where
  | creditor | debtors
  deriving DecidableEq

def side : Deed P → Side
  | .assign .. | .jointSale .. => .creditor
  | .assume .. | .substitute .. => .debtors

def agreesAt (s : Side) (a b : Roles P) : Prop :=
  match s with
  | .creditor => a.creditor = b.creditor
  | .debtors => a.debtors = b.debtors

instance (s : Side) (a b : Roles P) : Decidable (agreesAt s a b) := by
  cases s <;> unfold agreesAt <;> infer_instance

theorem reflexive (s : Side) (a : Roles P) : agreesAt s a a := by cases s <;> rfl

theorem precedes (s : Side) (a b c : Roles P) (h : agreesAt s a b) (k : agreesAt s b c) :
    agreesAt s a c := by
  cases s <;> simp only [agreesAt] at * <;> exact h.trans k

variable (seen : Moment) (ch : ClaimTransfer.Character)
theorem sideOf (d : Deed P) (s : Step P) (v : proven seen ch d s) (who : Side)
    (diff : ¬agreesAt who s.prior s.next) : side d = who := by
  cases d with
  | assign => obtain ⟨_,_,_,_,_,rfl⟩ := v; cases who; rfl; exact False.elim (diff rfl)
  | jointSale => obtain ⟨_,_,_,rfl⟩ := v; cases who; rfl; exact False.elim (diff rfl)
  | assume => obtain ⟨_,_,_,_,_,_,rfl⟩ := v; cases who; exact False.elim (diff rfl); rfl
  | substitute => obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := v; cases who; exact False.elim (diff rfl); rfl

theorem cause (c : Card P) (a b : Layout P) (ds : List (Deed P)) (h : Valid c seen ch a ds b)
    (who : Side) (i : Nat) (diff : ¬agreesAt who (a i).current (b i).current) :
    ∃ d ∈ ds, side d = who ∧ inside (scope d) i ∧
      ∃ s, proven seen ch d s ∧ agreesAt who s.next (b i).current := by
  induction h with
  | done => exact False.elim (diff (reflexive ..))
  | @step a b d ds s p k _ ih =>
    by_cases same : agreesAt who (write s a i).current (b i).current
    · rw [write] at same
      split at same
      · next u =>
        have e := (k.2.2.2.2 i u).1
        rw [e] at diff
        have changeAt := fun g => diff (precedes _ _ _ _ g same)
        exact ⟨d,.head _,sideOf _ _ _ _ p who changeAt,by rw [← (recorded _ _ _ _ p).2]; exact u,s,p,same⟩
      exact False.elim (diff same)
    obtain ⟨x,m,u⟩ := ih same
    exact ⟨x,.tail _ m,u⟩

end Missing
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
