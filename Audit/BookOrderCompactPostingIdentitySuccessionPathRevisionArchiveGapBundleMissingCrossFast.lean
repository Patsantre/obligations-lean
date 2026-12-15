import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossProbes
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

def compatiblePair := compatible (pair old new kind [] prior revised) [false,true]

theorem compatible105 (rows : List (Row P)) (ds : Batch P) (f : Source files → String)
    (xs : List Adjustment) (ok : solves rows prior revised ds f xs) :
    compatiblePair old new kind prior revised = true := by
  obtain ⟨ledger,h,_⟩ := ledger105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok.2
  have full : ∀ i : Bool, i ∈ [false,true] := by intro i; cases i <;> simp
  have yes := (compatible_exact _ _ full).mpr ⟨ledger,h⟩
  exact yes

variable [DecidableEq (Source files)] (guesses : List (List (Row P)))
def triage : Option Report :=
  if incomplete new known guesses then none else
    if compatiblePair old new kind prior revised then
      review files watch eqs js qs es old new kind known guesses prior revised
    else some (summarize guesses.length [])

theorem triage105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    triage files watch eqs js qs es old new kind known prior revised guesses =
    assess files watch eqs js qs es old new kind known guesses prior revised := by
  rw [triage,review105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]
  cases k : compatiblePair old new kind prior revised with
  | true => cases v : incomplete new known guesses <;> simp [assess,v]
  | false =>
    have empty : viable files watch eqs js qs es old new kind known guesses prior revised = [] := by
      cases h : viable files watch eqs js qs es old new kind known guesses prior revised with
      | nil => rfl
      | cons m ms =>
        obtain ⟨_,ds,f,xs,ok⟩ := (viable105 files watch eqs js qs es old new kind known guesses
          prior revised cj cq ce m).mp (by rw [h]; exact .head _)
        have yes := compatible105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
        rw [k] at yes
        contradiction
    simp [assess,empty]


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
