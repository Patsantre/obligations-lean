import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossBridge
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


def sourceAt (x : Coordinate) (e : Edition P) (c : Card P) :=
  atUnit x.unit x.cut (groupFor e.kind e.docs c)

def present (x : Coordinate) (e : Edition P) (c : Card P) :=
  c ∈ obligations e.book ∧ code c.target = x.debt

/-- Рёбра могут происходить из разных проверок и даже разных наборов дел.
    В промежуточной версии должна сохраниться карточка нужного долга. -/
inductive Chain (x : Coordinate) : Edition P → Edition P → Prop where
  | checked {J B Q R : Type} [DecidableEq J] [DecidableEq B]
      {files : J → Dossier P B} {watch : Q → FiniteConsistency.Entry J} {eqs : R → Equation J}
      {js : List J} {qs : List Q} {es : List R}
      {old new : Snapshot P} {kind : DebtId → ClaimTransfer.Character} {docs : List (Deed P)}
      {prior revised : List (Demand P)} {f : Source files → String} {xs : List Adjustment}
      (ok : complete files watch eqs js qs es old new kind docs prior revised f xs) (i j : Bool) :
      Chain x (pair old new kind docs prior revised i) (pair old new kind docs prior revised j)
  | shared {a b : Edition P}
      (same : ∀ c d, present x a c → present x b d → sourceAt x a c = sourceAt x b d) : Chain x a b
  | join {a b z : Edition P} (c : Card P) (keep : present x b c)
      (left : Chain x a b) (right : Chain x b z) : Chain x a z

theorem chainBasis (x : Coordinate) (a b : Edition P) (path : Chain x a b)
    (c d : Card P) (l : present x a c) (r : present x b d) :
    sourceAt x a c = sourceAt x b d := by
  induction path generalizing c d with
  | checked ok i j =>
    have same := pairKeys _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok i j c l.1 d r.1 (l.2.trans r.2.symm)
    cases i <;> cases j <;> simp only [sourceAt,atUnit,initial,visible,chronological,groupFor,
      pair,Bool.false_eq_true,if_false,if_true,same]
  | shared same => exact same c d l r
  | join m h _ _ ih jh => exact (ih c m l h).trans (jh m d h r)

variable {I : Type} (ed : I → Edition P)

def linkedUnits :=
  ∀ j k q p c d i, witnesses (ed j) q c i → witnesses (ed k) p d i →
    address q = address p → q.span.cut = p.span.cut → Chain (point q i) (ed j) (ed k)

theorem chainLedger (valid : ∀ i, (ed i).valid) (links : linkedUnits ed) :
    ∃ ledger, exactLedger ed ledger ∧ ∀ alt, exactLedger ed alt → alt = ledger := by
  apply oneLedger _ valid
  intro j k q p c d i u v id cut
  have path := links j k q p c d i u v id cut
  have left : present (point q i) (ed j) c := ⟨u.2.2.1,congrArg code u.2.2.2⟩
  have right : present (point q i) (ed k) d :=
    ⟨v.2.2.1,(congrArg code v.2.2.2).trans id.symm⟩
  have eq := chainBasis _ _ _ path c d left right
  simp only [sourceAt,point,cut] at eq
  simp only [basisFor,cut]
  exact eq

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
