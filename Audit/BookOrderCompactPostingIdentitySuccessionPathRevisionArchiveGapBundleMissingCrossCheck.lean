import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossBooks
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
namespace Cross
variable (kind : DebtId → ClaimTransfer.Character)
    (left right : Snapshot P) (before after : List (Demand P))

theorem commonRoles (docs : List (Deed P)) (a : continuous kind docs left before)
    (b : continuous kind docs right after) (same : consistentKeys left right)
    (q p : Demand P) (i : Nat) (u : q ∈ before) (v : p ∈ after)
    (id : address p = address q) (cut : q.span.cut = p.span.cut)
    (x : within q i) (y : within p i) : q.roles = p.roles := by
  have eq (who : Side) : agreesAt who q.roles p.roles := by
    apply Classical.byContradiction
    intro ne
    have le : p.span.cut.before q.span.cut = false := by simp [cut,Moment.before]
    obtain ⟨d,_,h⟩ := twoBooks kind left right before after ⟨q,p,who,i⟩ docs a b same
      ⟨u,v,id,le,x,y,ne⟩
    have k : q.span.cut.before (date d) = true := h.2.2.1
    have t : p.span.cut.before (date d) = false := h.2.2.2.1
    rw [cut,t] at k
    contradiction
  have c := eq .creditor
  have d := eq .debtors
  change q.roles.creditor = p.roles.creditor at c
  change q.roles.debtors = p.roles.debtors at d
  exact (by cases r : q.roles <;> cases s : p.roles <;> rw [r,s] at c d <;> simp_all)

end Cross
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
