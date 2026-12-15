import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingScan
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (known : List (Row P)) (guesses : List (List (Row P)))
variable (prior revised : List (Demand P))

local notation "solves" => Bundle.solution files watch eqs js qs es old new kind
local notation "pool" => viable files watch eqs js qs es old new kind known guesses prior revised
local notation "fitsCase" => explainsCase files watch eqs js qs es old new kind known guesses prior revised
local notation "least" => minimalCase files watch eqs js qs es old new kind known guesses prior revised

variable (seen : Moment) (g : GapAt P)
def flagged :=
  (seen = old.input.seen ∧ g ∈ scan old new kind known seen prior) ∨
  (seen = new.input.seen ∧ g ∈ scan old new kind known seen revised)

def candidate := canExplain old new kind seen g.first g.last g.who g.unit

theorem scan105 (extra : List (Row P)) (batch : Batch P) (f : Source files → String)
    (xs : List Adjustment)
    (ok : solves (known ++ extra) prior revised batch f xs)
    (missing : flagged old new kind known prior revised seen g) :
    ∃ row ∈ extra, candidate old new kind seen g row = true ∧
      ∃ d ∈ batch.join, relevant kind seen g.first g.last g.who g.unit d ∧
        ∃ chunk ∈ candidates old new row, d ∈ chunk := by
  simp only [flagged,scan_exact] at missing
  apply need105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
  · rcases missing with ⟨e,u,_⟩|⟨e,u,_⟩
    · exact .inl ⟨e,u⟩
    exact .inr ⟨e,u⟩
  exact missing.elim (fun h => h.2.2) (fun h => h.2.2)

theorem noBase (missing : flagged old new kind known prior revised seen g) :
    ¬ ∃ ds f xs, solves known prior revised ds f xs := by
  rintro ⟨ds,f,xs,ok⟩
  obtain ⟨_,m,_⟩ := scan105 files watch eqs js qs es old new kind known prior revised seen g
    [] ds f xs (by simpa using ok) missing
  cases m

theorem usesBlock (missing : flagged old new kind known prior revised seen g)
    (m : Mask) (ok : fitsCase m) :
    ∃ i block, guesses.get? i = some block ∧ uses m i ∧
      block.any (candidate old new kind seen g) = true := by
  obtain ⟨_,ds,f,xs,h⟩ := ok
  obtain ⟨row,r,a,_⟩ := scan105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h missing
  obtain ⟨i,block,k,u,v⟩ := (retained ..).mp r
  exact ⟨i,block,k,u,List.any_eq_true.mpr ⟨row,v,a⟩⟩

variable [DecidableEq (Source files)]
theorem onlyBlock (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (missing : flagged old new kind known prior revised seen g)
    (nonempty : ∃ m, fitsCase m) (index : Nat)
    (only : ∀ i block, guesses.get? i = some block →
      block.any (candidate old new kind seen g) = true → i = index) :
    necessary pool index = true := by
  refine (necessary105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce _).mpr ⟨nonempty,?_⟩
  intro m ok
  obtain ⟨i,b,k,u,v⟩ := usesBlock _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ missing m ok
  exact (only i b k v) ▸ u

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
