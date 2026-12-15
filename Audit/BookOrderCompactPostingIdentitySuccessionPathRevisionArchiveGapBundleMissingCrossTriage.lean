import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossConflict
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (known : List (Row P)) (extra : List (Row P))
variable (prior revised : List (Demand P))

local notation "solves" => Bundle.solution files watch eqs js qs es old new kind

def collisions :=
  let same := fun (g : GapAt P) => decide (g.first.span.cut = g.last.span.cut)
  conflicts old new kind prior revised ++
  ((Missing.scan old new kind [] old.input.seen prior).filter same ++
   (Missing.scan old new kind [] new.input.seen revised).filter same)

theorem collisions105 (g : GapAt P) (h : g ∈ collisions old new kind prior revised) :
    ¬ ∃ rows ds f xs, solves rows prior revised ds f xs := by
  rcases (inUnion ..).mp h with across|withinBook
  · exact impossible105 files watch eqs js qs es old new kind prior revised g across
  rintro ⟨rows,ds,f,xs,ok⟩
  have stop (t : Moment) (m : flagged old new kind [] prior revised t g)
      (e : g.first.span.cut = g.last.span.cut) : False := by
    obtain ⟨_,_,_,_,_,r,_⟩ := Missing.scan105 files watch eqs js qs es old new kind []
      prior revised t g rows ds f xs ok m
    have u := r.2.2.1
    rw [e,r.2.2.2.1] at u
    contradiction
  simp only [inUnion,List.mem_filter,decide_eq_true_eq] at withinBook
  rcases withinBook with ⟨m,e⟩|⟨m,e⟩
  · exact stop _ (.inl ⟨rfl,m⟩) e
  exact stop _ (.inr ⟨rfl,m⟩) e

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
