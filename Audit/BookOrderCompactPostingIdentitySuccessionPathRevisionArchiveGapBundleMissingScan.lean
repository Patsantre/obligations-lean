import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingAbsent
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

structure GapAt (P : Type) where
  first : Demand P
  last : Demand P
  who : Side
  unit : Nat

variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character)
    (known : List (Row P)) (seen : Moment) (claims : List (Demand P))

def proposalsFor (q p : Demand P) (who : Side) :=
  (through q.span.size).map fun i => GapAt.mk q p who (q.span.lo + i)

def windows :=
  claims.bind fun q => claims.bind fun p =>
    proposalsFor q p .creditor ++ proposalsFor q p .debtors

theorem includedWindow (q p : Demand P) (who : Side) (i : Nat) :
    GapAt.mk q p who i ∈ windows claims ↔
      q ∈ claims ∧ p ∈ claims ∧ q.span.lo ≤ i ∧ i ≤ q.span.lo + q.span.size := by
  cases who <;> simp [windows,Consistency.Composition.member_bind,inUnion,proposalsFor,
    List.mem_map,through_exact,and_assoc]
  all_goals
    constructor
    · rintro ⟨_,u,_,v,j,h,rfl,rfl,rfl⟩
      exact ⟨u,v,by omega,by omega⟩
    rintro ⟨u,v,l,r⟩
    exact ⟨q,u,p,v,i-q.span.lo,by omega,rfl,rfl,by omega⟩

def test (g : GapAt P) :=
  let q := g.first
  let p := g.last
  let i := g.unit
  decide (address p = address q ∧ p.span.cut.before q.span.cut = false ∧
    q.span.lo ≤ i ∧ i < q.span.lo + q.span.size ∧ p.span.lo ≤ i ∧ i < p.span.lo + p.span.size ∧
    ¬agreesAt g.who q.roles p.roles) &&
    !(known.any (canExplain old new kind seen q p g.who i))

def scan := (windows claims).filter (test old new kind known seen)

theorem scan_exact (g : GapAt P) :
    g ∈ scan old new kind known seen claims ↔
      discrepancy g.first g.last g.who g.unit claims ∧
      known.any (canExplain old new kind seen g.first g.last g.who g.unit) = false := by
  rcases g with ⟨q,p,who,i⟩
  simp only [scan,List.mem_filter,includedWindow,test,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',discrepancy,within,and_assoc]
  constructor
  · rintro ⟨a,b,_,_,h⟩
    exact ⟨a,b,h⟩
  rintro ⟨a,b,h⟩
  exact ⟨a,b,h.2.2.1,Nat.le_of_lt h.2.2.2.1,h⟩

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
