import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossPositions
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


variable {I : Type} (ed : I → Edition P) (indices : List I) (x : Coordinate)

def observations :=
  ((indices.bind fun j => (ed j).claims).filter fun q =>
    decide (point q x.unit = x ∧ within q x.unit)).map Demand.roles

theorem observations_exact (all : ∀ i, i ∈ indices) (v : Roles P) :
    v ∈ observations ed indices x ↔ stated ed x v := by
  simp only [observations,List.mem_map,List.mem_filter,Consistency.Composition.member_bind,
    decide_eq_true_eq]
  constructor
  · rintro ⟨q,⟨⟨j,_,m⟩,e,w⟩,rfl⟩
    exact ⟨j,q,m,w,e,rfl⟩
  rintro ⟨j,q,m,w,e,rfl⟩
  exact ⟨q,⟨⟨j,all j,m⟩,e,w⟩,rfl⟩

def different (y : Roles P) : List (Roles P) → Option (Roles P)
  | [] => none
  | z :: zs => if y = z then different y zs else some z

theorem absentDifference (y : Roles P) (ys : List (Roles P)) (h : different y ys = none) :
    ∀ z ∈ ys, y = z := by
  induction ys with
  | nil => simp
  | cons z zs ih =>
    rw [different] at h
    split at h
    · rename_i e
      rintro w m
      rcases List.mem_cons.mp m with rfl|u
      · exact e
      exact ih h w u
    contradiction

theorem presentDifference (y : Roles P) (ys : List (Roles P)) (z : Roles P)
    (h : different y ys = some z) : y ≠ z ∧ z ∈ ys := by
  induction ys with
  | nil => contradiction
  | cons w ws ih =>
    rw [different] at h
    split at h
    · exact ⟨(ih h).1,.tail _ (ih h).2⟩
    rename_i e
    cases h
    exact ⟨e,.head _⟩

def query : Except (Roles P × Roles P) (Option (Roles P)) :=
  match observations ed indices x with
  | [] => .ok none
  | y :: ys =>
    match different y ys with
    | none => .ok (some y)
    | some z => .error (y,z)

theorem query_exact (all : ∀ i, i ∈ indices) (v : Option (Roles P)) :
    query ed indices x = .ok v ↔ ∀ z, v = some z ↔ stated ed x z := by
  simp only [← observations_exact ed indices x all]
  unfold query
  cases observations ed indices x with
  | nil => cases v <;> simp
  | cons y ys =>
    dsimp only
    cases k : different y ys with
    | none =>
      have same : ∀ z ∈ ys, y = z := absentDifference y ys k
      simp only [Except.ok.injEq,List.mem_cons]
      constructor
      · rintro rfl z
        exact ⟨fun e => .inl (Option.some.inj e).symm,fun m =>
          congrArg some (m.elim Eq.symm (same z))⟩
      intro t
      exact ((t y).mpr (.inl rfl)).symm
    | some z =>
      obtain ⟨ne,m⟩ := presentDifference _ _ _ k
      dsimp only
      constructor
      · intro e; contradiction
      intro t
      exact False.elim (ne (Option.some.inj (((t y).mpr (.head _)).symm.trans
        ((t z).mpr (.tail _ m)))))

theorem query_ledger (all : ∀ i, i ∈ indices) (ledger : Coordinate → Option (Roles P))
    (ok : exactLedger ed ledger) : query ed indices x = .ok (ledger x) :=
  (query_exact _ _ _ all _).mpr (ok x)

theorem conflictWitness (all : ∀ i, i ∈ indices) (p : Roles P × Roles P)
    (reported : query ed indices x = .error p) :
    p.1 ≠ p.2 ∧ stated ed x p.1 ∧ stated ed x p.2 := by
  simp only [← observations_exact ed indices x all]
  unfold query at reported
  cases u : observations ed indices x with
  | nil => rw [u] at reported; contradiction
  | cons y ys =>
    rw [u] at reported
    dsimp only at reported
    cases t : different y ys with
    | none => rw [t] at reported; contradiction
    | some z =>
      rw [t] at reported
      cases reported
      obtain ⟨ne,m⟩ := presentDifference _ _ _ t
      exact ⟨ne,.head _,.tail _ m⟩

theorem chainQuery (all : ∀ i, i ∈ indices) (valid : ∀ i, (ed i).valid)
    (links : linkedUnits ed) :
    ∃ ledger, exactLedger ed ledger ∧ ∀ u, query ed indices u = .ok (ledger u) := by
  obtain ⟨ledger,h,_⟩ := chainLedger ed valid links
  exact ⟨ledger,h,fun u => query_ledger _ _ u all _ h⟩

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
