import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossCheck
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

variable (before after : List (Demand P))
def pairsOf :=
  before.bind fun q => after.bind fun p =>
    proposalsFor q p .creditor ++ proposalsFor q p .debtors

theorem includedWindow (q p : Demand P) (who : Side) (i : Nat) :
    GapAt.mk q p who i ∈ pairsOf before after ↔
      q ∈ before ∧ p ∈ after ∧ q.span.lo ≤ i ∧ i ≤ q.span.lo + q.span.size := by
  cases who <;> simp [pairsOf,Consistency.Composition.member_bind,inUnion,proposalsFor,
    List.mem_map,through_exact,and_assoc]
  all_goals
    constructor
    · rintro ⟨_,u,_,v,j,h,rfl,rfl,rfl⟩
      exact ⟨u,v,by omega,by omega⟩
    rintro ⟨u,v,l,r⟩
    exact ⟨q,u,p,v,i-q.span.lo,by omega,rfl,rfl,by omega⟩


variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character)
    (known : List (Row P)) (later : Moment)
def changed (g : GapAt P) :=
  let q := g.first
  let p := g.last
  let i := g.unit
  decide (address p = address q ∧ p.span.cut.before q.span.cut = false ∧
    q.span.lo ≤ i ∧ i < q.span.lo + q.span.size ∧ p.span.lo ≤ i ∧ i < p.span.lo + p.span.size ∧
    ¬agreesAt g.who q.roles p.roles)

def scan := (pairsOf before after).filter fun g =>
  changed g && !(known.any (Missing.candidate old new kind later g))

theorem scan_exact (g : GapAt P) :
    g ∈ scan before after old new kind known later ↔
      differs before after g ∧ known.any (Missing.candidate old new kind later g) = false := by
  rcases g with ⟨q,p,who,i⟩
  simp only [scan,List.mem_filter,includedWindow,changed,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',differs,within,and_assoc]
  constructor
  · rintro ⟨a,b,_,_,h⟩
    exact ⟨a,b,h⟩
  rintro ⟨a,b,h⟩
  exact ⟨a,b,h.2.2.1,Nat.le_of_lt h.2.2.2.1,h⟩

def both := (scan before after old new kind known new.input.seen).map
    (fun g => (true,g)) ++
  (scan after before old new kind known old.input.seen).map (fun g => (false,g))

theorem both_exact (forward : Bool) (g : GapAt P) :
    (forward,g) ∈ both before after old new kind known ↔
    oriented (if forward then old else new) (if forward then new else old) g old new before after ∧
      (if forward then differs before after g else differs after before g) ∧
      known.any (Missing.candidate old new kind
        (if forward then new.input.seen else old.input.seen) g) = false := by
  cases forward <;> simp [both,inUnion,List.mem_map,scan_exact,oriented]
  · exact fun h _ => .inr h
  exact fun h _ => .inl h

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
