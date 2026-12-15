import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossBasis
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


structure Edition (P : Type) where
  book : Snapshot P
  claims : List (Demand P)
  docs : List (Deed P)
  kind : DebtId → ClaimTransfer.Character

def Edition.valid (e : Edition P) := continuous e.kind e.docs e.book e.claims

structure Coordinate where
  debt : DebtId
  cut : Moment
  unit : Nat
  deriving DecidableEq

def point (q : Demand P) (i : Nat) : Coordinate := ⟨address q,q.span.cut,i⟩

def witnesses (e : Edition P) (q : Demand P) (c : Card P) (i : Nat) :=
  q ∈ e.claims ∧ within q i ∧ c ∈ obligations e.book ∧ c.target = q.span.target

def basisFor (e : Edition P) (q : Demand P) (c : Card P) (i : Nat) :=
  atUnit i q.span.cut (groupFor e.kind e.docs c)

variable {I : Type} (series : I → Edition P)

/-- Сопоставляются только единицы, заявленные в обеих версиях. -/
def aligned :=
  ∀ j k q p c d i, witnesses (series j) q c i → witnesses (series k) p d i →
    address q = address p → q.span.cut = p.span.cut →
    basisFor (series j) q c i = basisFor (series k) p d i

def stated (x : Coordinate) (z : Roles P) :=
  ∃ j q, q ∈ (series j).claims ∧ within q x.unit ∧ point q x.unit = x ∧ q.roles = z

theorem single (valid : ∀ j, (series j).valid) (same : aligned series)
    (x : Coordinate) (y z : Roles P) (l : stated series x y) (r : stated series x z) :
    y = z := by
  obtain ⟨j,q,u,h,l,rfl⟩ := l
  obtain ⟨k,p,v,g,r,rfl⟩ := r
  obtain ⟨c,m,t,a,_,ha,qa,_⟩ := valid j q u
  obtain ⟨d,n,s,b,_,hb,pb,_⟩ := valid k p v
  have eq := l.trans r.symm
  have ref := same j k q p c d x.unit ⟨u,h,m,t⟩ ⟨v,g,n,s⟩
    (congrArg Coordinate.debt eq) (congrArg Coordinate.cut eq)
  have slots := sameUnit _ _ _ _ _ _ _ _ _ ha hb ref
  have qx : (a x.unit).current = q.roles := Option.some.inj (qa _ h)
  have px : (b x.unit).current = p.roles := Option.some.inj (pb _ g)
  rw [← qx,← px,slots]

def exactLedger (ledger : Coordinate → Option (Roles P)) :=
  ∀ x z, ledger x = some z ↔ stated series x z

theorem fromSingle (law : ∀ x y z, stated series x y → stated series x z → y = z) :
    ∃ ledger, exactLedger series ledger ∧ ∀ alt, exactLedger series alt → alt = ledger := by
  let _ : ∀ x, Decidable (∃ z, stated series x z) := fun _ => Classical.propDecidable _
  let ledger : Coordinate → Option (Roles P) := fun x =>
    if h : ∃ z, stated series x z then some (Classical.choose h) else none
  have ok : exactLedger series ledger := by
    intro x z
    dsimp [ledger]
    split
    · rename_i h
      have chosen := Classical.choose_spec h
      constructor
      · intro e
        exact (Option.some.inj e) ▸ chosen
      exact fun m => congrArg some (law _ _ _ chosen m)
    rename_i h
    exact ⟨by intro e; contradiction, fun m => False.elim (h ⟨z,m⟩)⟩
  refine ⟨ledger,ok,?_⟩
  intro alt ha
  funext x
  cases a : alt x with
  | some z => exact ((ok x z).mpr ((ha x z).mp a)).symm
  | none =>
    cases b : ledger x with
    | none => rfl
    | some z =>
      have h := (ha x z).mpr ((ok x z).mp b)
      rw [a] at h
      contradiction

theorem oneLedger (valid : ∀ j, (series j).valid) (same : aligned series) :
    ∃ ledger, exactLedger series ledger ∧ ∀ alt, exactLedger series alt → alt = ledger := by
  exact fromSingle series (single series valid same)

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
