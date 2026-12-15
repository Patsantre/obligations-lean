import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossScreen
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

def conflicts :=
  (scan prior revised old new kind [] new.input.seen).filter fun g =>
    decide (g.first.span.cut = g.last.span.cut)

theorem conflicts_exact (g : GapAt P) :
    g ∈ conflicts old new kind prior revised ↔
      differs prior revised g ∧ g.first.span.cut = g.last.span.cut := by
  simp only [conflicts,List.mem_filter,scan_exact,List.any_nil,and_true,decide_eq_true_eq]

theorem impossible105 (g : GapAt P) (h : g ∈ conflicts old new kind prior revised) :
    ¬ ∃ rows ds f xs, solves rows prior revised ds f xs := by
  rintro ⟨rows,ds,f,xs,ok⟩
  obtain ⟨d,s⟩ := (conflicts_exact ..).mp h
  exact simultaneous files watch eqs js qs es old new kind [] rows prior revised
    g ds f xs ok (.inl ⟨rfl,rfl,d⟩) s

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
