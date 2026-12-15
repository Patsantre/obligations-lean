import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossSeries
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
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (docs : List (Deed P))
variable (prior revised : List (Demand P))

local notation "accepted" => complete files watch eqs js qs es old new kind docs prior revised

def pair (b : Bool) : Edition P :=
  if b then ⟨new,revised,docs,kind⟩ else ⟨old,prior,docs,kind⟩

theorem pairKeys (f : Source files → String) (xs : List Adjustment)
    (ok : accepted f xs) (i j : Bool) :
    consistentKeys (pair old new kind docs prior revised i).book
      (pair old new kind docs prior revised j).book := by
  obtain ⟨_,_,_,reg,plan,⟨idx,g,_⟩,h⟩ := ok
  have across : consistentKeys old new := by
    intro x u y v e
    exact (cards _ _ _ _ _ _ _ _ _ _ _ _ _ _ h x y u v e).1
  cases i <;> cases j
  · intro x u y v e
    have a := g.1 x (List.mem_append_of_mem_left _ u)
    have b := g.1 y (List.mem_append_of_mem_left _ v)
    rw [e,b] at a
    cases a
    rfl
  · exact across
  · exact fun x u y v e => (across y v x u e.symm).symm
  obtain ⟨_,_,_,_,⟨⟨_,keyIndex⟩,_⟩,_⟩ := h
  obtain ⟨k,w⟩ := keyIndex
  intro x u y v e
  have a := w.1 x u
  rw [e,w.1 y v] at a
  cases a
  rfl

theorem alignedDocs {I : Type} (ed : I → Edition P)
    (common : ∀ i j, consistentKeys (ed i).book (ed j).book)
    (records : ∀ i j, (ed i).docs = (ed j).docs) : aligned ed := by
  intro i j q p c d n u v id cut
  have eq := common i j c u.2.2.1 d v.2.2.1
    ((congrArg code u.2.2.2).trans (id.trans (congrArg code v.2.2.2.symm)))
  simp only [basisFor,atUnit,initial,visible,chronological,groupFor,eq,cut,records i j]

theorem ledger105 (f : Source files → String) (xs : List Adjustment) (ok : accepted f xs) :
    ∃ ledger, exactLedger (pair old new kind docs prior revised) ledger ∧
      ∀ alt, exactLedger (pair old new kind docs prior revised) alt → alt = ledger := by
  obtain ⟨a,b⟩ := continuity105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok
  apply oneLedger
  · intro i
    cases i
    · exact a
    exact b
  apply alignedDocs _ (pairKeys _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok)
  intro i j
  cases i <;> cases j <;> rfl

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
