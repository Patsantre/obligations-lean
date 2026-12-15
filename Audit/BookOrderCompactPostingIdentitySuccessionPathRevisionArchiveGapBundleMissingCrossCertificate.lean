import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossScan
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
variable (forward : Bool) (g : GapAt P)
def momentOf (a b : Snapshot P) (flag : Bool) := if flag then a.input.seen else b.input.seen
local notation "lastSeen" => momentOf new old forward
local notation "suggest" => Missing.candidate old new kind lastSeen g
local notation "foundGap" => (forward,g) ∈ both prior revised old new kind known

theorem scan105 (batch : Batch P) (f : Source files → String) (xs : List Adjustment)
    (ok : solves (known ++ extra) prior revised batch f xs) (missing : foundGap) :
    ∃ row ∈ extra, suggest row = true ∧
      ∃ d ∈ batch.join, relevant kind lastSeen g.first g.last g.who g.unit d ∧
        ∃ chunk ∈ candidates old new row, d ∈ chunk := by
  obtain ⟨diff,_,gap⟩ := (both_exact ..).mp missing
  have bound : bounded old new batch.join := fun d m =>
    historyBound _ _ _ _ ok.2.1 ok.2.2.1 ok.2.2.2.1 d m
  have read := (Bundle.readings_exact _ _ _ _ bound).mpr ok.1
  obtain ⟨d,m,k⟩ := cause105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok diff
  have h : relevant kind lastSeen g.first g.last g.who g.unit d := by
    cases forward <;> exact k
  obtain ⟨row,n,v,b⟩ := Missing.origin _ _ _ _ _ _ _ _ _ _ _ read m h
  rcases (inUnion ..).mp n with a|a
  · have eq : known.any suggest = true := List.any_eq_true.mpr ⟨row,a,v⟩
    change known.any suggest = false at gap
    rw [gap] at eq
    contradiction
  exact ⟨row,a,v,d,m,h,b⟩

theorem noBase (missing : foundGap) :
    ¬ ∃ ds f xs, solves known prior revised ds f xs := by
  rintro ⟨ds,f,xs,h⟩
  obtain ⟨_,m,_⟩ := scan105 files watch eqs js qs es old new kind known [] prior revised
    forward g ds f xs (by simpa using h) missing
  cases m

theorem simultaneous (batch : Batch P) (f : Source files → String) (xs : List Adjustment)
    (ok : solves (known ++ extra) prior revised batch f xs)
    (diff : oriented old new g old new prior revised)
    (same : g.first.span.cut = g.last.span.cut) :
    False := by
  obtain ⟨d,_,t⟩ := cause105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok diff
  have u := t.2.2.1
  rw [same,t.2.2.2.1] at u
  contradiction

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
