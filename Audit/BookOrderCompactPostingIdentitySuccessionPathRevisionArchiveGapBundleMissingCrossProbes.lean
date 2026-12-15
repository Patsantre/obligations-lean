import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossQuery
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


variable {I : Type} (ed : I → Edition P) (indices : List I)

def probes := (indices.bind fun j => (ed j).claims).map fun q => point q q.span.lo

theorem boundary (all : ∀ i, i ∈ indices) (x : Coordinate) (y z : Roles P)
    (l : stated ed x y) (r : stated ed x z) :
    ∃ b ∈ probes ed indices, stated ed b y ∧ stated ed b z := by
  obtain ⟨j,q,u,h,l,rfl⟩ := l
  obtain ⟨k,p,v,g,r,rfl⟩ := r
  let i := max q.span.lo p.span.lo
  have eq : point q i = point p i := by
    have d : address q = address p := congrArg Coordinate.debt (l.trans r.symm)
    have t : q.span.cut = p.span.cut := congrArg Coordinate.cut (l.trans r.symm)
    simp only [point,d,t]
  have w : within q i ∧ within p i := by
    unfold within at *
    dsimp [i]
    omega
  refine ⟨point q i,?_,⟨j,q,u,w.1,rfl,rfl⟩,⟨k,p,v,w.2,eq.symm,rfl⟩⟩
  simp only [probes,List.mem_map,Consistency.Composition.member_bind]
  by_cases a : p.span.lo ≤ q.span.lo
  · exact ⟨q,⟨j,all j,u⟩,congrArg (point q) (by dsimp [i]; omega)⟩
  rw [eq]
  exact ⟨p,⟨k,all k,v⟩,congrArg (point p) (by dsimp [i]; omega)⟩

def clearAt (x : Coordinate) : Bool :=
  match query ed indices x with
  | .ok _ => true
  | .error _ => false

def compatible := (probes ed indices).all (clearAt ed indices)

def tabulate (x : Coordinate) : Option (Roles P) :=
  match query ed indices x with
  | .ok v => v
  | .error _ => none

theorem acceptAll (all : ∀ i, i ∈ indices) (ok : compatible ed indices = true)
    (x : Coordinate) : query ed indices x = .ok (tabulate ed indices x) := by
  unfold tabulate
  cases h : query ed indices x with
  | ok => rfl
  | error p =>
    obtain ⟨ne,l,r⟩ := conflictWitness _ _ _ all p h
    obtain ⟨b,m,u,v⟩ := boundary _ _ all _ _ _ l r
    have flag := List.all_eq_true.mp ok b m
    unfold clearAt at flag
    cases t : query ed indices b with
    | error => rw [t] at flag; contradiction
    | ok a =>
      have e := (query_exact _ _ _ all _).mp t
      exact False.elim (ne (Option.some.inj (((e _).mpr u).symm.trans ((e _).mpr v))))

theorem compatible_exact (all : ∀ i, i ∈ indices) :
    compatible ed indices = true ↔ ∃ ledger, exactLedger ed ledger := by
  constructor
  · intro ok
    exact ⟨tabulate ed indices,fun x => (query_exact _ _ _ all _).mp (acceptAll _ _ all ok x)⟩
  rintro ⟨ledger,h⟩
  apply List.all_eq_true.mpr
  intro x _
  rw [clearAt,query_ledger _ _ _ all _ h]

theorem rejection (all : ∀ i, i ∈ indices) (failed : compatible ed indices = false) :
    ∃ x ∈ probes ed indices, ∃ y z, y ≠ z ∧ stated ed x y ∧ stated ed x z := by
  apply Classical.byContradiction
  intro noneFound
  have ok : compatible ed indices = true := by
    apply List.all_eq_true.mpr
    intro x m
    unfold clearAt
    cases h : query ed indices x with
    | ok => rfl
    | error p => exact False.elim (noneFound ⟨x,m,p.1,p.2,conflictWitness _ _ _ all p h⟩)
  rw [failed] at ok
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
