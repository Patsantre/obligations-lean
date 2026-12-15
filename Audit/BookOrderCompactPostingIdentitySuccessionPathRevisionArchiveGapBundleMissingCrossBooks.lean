import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossReason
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
    (left right : Snapshot P) (before after : List (Demand P)) (g : GapAt P)

def differs :=
  g.first ∈ before ∧ g.last ∈ after ∧ address g.last = address g.first ∧
  g.last.span.cut.before g.first.span.cut = false ∧
  within g.first g.unit ∧ within g.last g.unit ∧ ¬agreesAt g.who g.first.roles g.last.roles

def consistentKeys :=
  ∀ c ∈ obligations left, ∀ e ∈ obligations right, code c.target = code e.target → c.target = e.target

theorem twoBooks (docs : List (Deed P)) (a : continuous kind docs left before)
    (b : continuous kind docs right after) (same : consistentKeys left right)
    (diff : differs before after g) :
    ∃ d ∈ docs, relevant kind right.input.seen g.first g.last g.who g.unit d := by
  obtain ⟨u,v,k,t,i,j,n⟩ := diff
  obtain ⟨c,m,x,A,_,h,w,_⟩ := a _ u
  obtain ⟨e,l,y,B,_,p,r,_⟩ := b _ v
  have id : code c.target = address g.first := congrArg code x
  have eq := same c m e l (id.trans (k.symm.trans (congrArg code y.symm)))
  exact between _ _ _ _ _ _ _ _ _ _ id eq _ _ h p t
    (Option.some.inj (w _ i)) (Option.some.inj (r _ j)) n

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (known : List (Row P)) (extra : List (Row P))
variable (prior revised : List (Demand P))

local notation "solves" => Bundle.solution files watch eqs js qs es old new kind

def oriented :=
  (left = old ∧ right = new ∧ differs prior revised g) ∨
  (left = new ∧ right = old ∧ differs revised prior g)

theorem cause105 (batch : Batch P) (f : Source files → String) (xs : List Adjustment)
    (ok : solves (known ++ extra) prior revised batch f xs)
    (diff : oriented left right g old new prior revised) :
    ∃ d ∈ batch.join, relevant kind right.input.seen g.first g.last g.who g.unit d := by
  obtain ⟨a,b⟩ := continuity105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok.2
  obtain ⟨_,_,_,_,_,_,c⟩ := ok.2
  have h : consistentKeys old new := by
    intro x u y v e
    exact (cards _ _ _ _ _ _ _ _ _ _ _ _ _ _ c x y u v e).1
  rcases diff with ⟨rfl,rfl,k⟩|⟨rfl,rfl,k⟩
  · exact twoBooks _ _ _ _ _ _ _ a b h k
  exact twoBooks _ _ _ _ _ _ _ b a (fun x u y v e => (h y v x u e.symm).symm) k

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
