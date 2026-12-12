import Audit.DatedObservations
import Audit.RecourseAllocation

namespace Obligations.Audit.RecourseTimeline
open Consistency PluralObligation Recourse RecourseAllocation RecourseAllocation.Reimbursement
open Surety (Moment)

private def dates (h : File n) (events : List (Transfer n n)) :=
  h.events.map Prod.fst ++ events.map Transfer.when

private theorem fold_filter (xs : List α) (p q : α → Bool) (same : ∀ x ∈ xs, p x = q x) :
    xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter,same x (.head _),ih (fun y hy => same y (.tail _ hy))]

private theorem payments_eq (events : List (Transfer m n)) (a b : Moment)
    (same : ∀ e ∈ events, a.before e.when = b.before e.when) : atCut events a = atCut events b := by
  funext i j
  induction events with
  | nil => rfl
  | cons e es ih =>
    change (if !a.before e.when && e.recipient == i && e.sender == j then e.amount + atCut es a i j else atCut es a i j) = _
    have tail := ih (fun x mem => same x (.tail _ mem))
    rw [same e (.head _),tail]
    rfl

def supported (h : File n) (events : List (Transfer n n)) (cut : Moment) :=
  let b := PluralConsistency.ledger h.toHistory cut
  Fits (atCut events cut) (initialExcess b h.shares) (fun j => h.shares.amount j - b.attributed j)

private theorem equivalent_at (h : File n) (events : List (Transfer n n)) (a b : Moment)
    (same : ∀ d ∈ dates h events, a.before d = b.before d) :
    supported h events a ↔ supported h events b := by
  have ext := fold_filter h.events (fun row => !a.before row.1) (fun row => !b.before row.1)
    (fun row mem => congrArg Bool.not (same _ (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨row,mem,rfl⟩))))
  have cash := payments_eq events a b (fun e mem =>
    same _ (List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨e,mem,rfl⟩)))
  simp only [supported,PluralConsistency.ledger,PluralConsistency.eventsAt,ext,cash]

private instance (h : File n) (events : List (Transfer n n)) (cut : Moment) :
    Decidable (supported h events cut) := by unfold supported Fits; infer_instance

/-- На срезе видны все события с отметкой, не превосходящей сам срез.
События с одной отметкой проверяются вместе. -/
def checkThrough (h : File n) (events : List (Transfer n n)) (horizon : Moment) : Bool :=
  DatedObservations.check (dates h events) horizon (fun t => decide (supported h events t))

theorem checkThrough_iff (h : File n) (events : List (Transfer n n)) (horizon : Moment) :
    checkThrough h events horizon = true ↔ ∀ t, horizon.before t = false → supported h events t := by
  have stable (a b : Moment) (same : ∀ d ∈ dates h events, a.before d = b.before d) :=
    equivalent_at h events a b same
  simpa only [checkThrough,decide_eq_true_eq] using
    (DatedObservations.check_iff (dates h events) horizon (fun t => decide (supported h events t))
      (fun a b same => by simpa only [decide_eq_true_eq] using stable a b same))

/-- При положительной проверке на любом срезе существует единая таблица
для всех требований и всех уже видимых возмещений. -/
theorem witnesses_through (h : File n) (events : List (Transfer n n)) (horizon : Moment) :
    checkThrough h events horizon = true ↔ ∀ cut, horizon.before cut = false →
      ∃ o, Composition.Witness (model n) ⟨h,cut,horizon,()⟩ o ∧
        ∀ i j, atCut events cut i j ≤ o.amount i j := by
  rw [checkThrough_iff]
  constructor
  · intro all cut inside
    exact (witness_at_cut_iff _ _).mpr (all cut inside)
  · intro all cut inside
    exact (witness_at_cut_iff _ _).mp (all cut inside)

def firstFailure (h : File n) (events : List (Transfer n n)) (horizon : Moment) :=
  DatedObservations.firstFailure (dates h events) horizon (fun t => decide (supported h events t))

theorem firstFailure_spec (h : File n) (events : List (Transfer n n)) (horizon : Moment) :
    match firstFailure h events horizon with
    | none => ∀ cut, horizon.before cut = false → supported h events cut
    | some t => horizon.before t = false ∧ ¬ supported h events t ∧
        ∀ cut, horizon.before cut = false → ¬ supported h events cut → cut.before t = false := by
  let test := fun t => decide (supported h events t)
  have spec := DatedObservations.firstFailure_spec (dates h events) horizon test
    (fun a b same => by simpa only [test,decide_eq_true_eq] using equivalent_at h events a b same)
  cases eq : firstFailure h events horizon with
  | none =>
    change DatedObservations.firstFailure (dates h events) horizon test = none at eq
    simpa [eq,test] using spec
  | some t =>
    change DatedObservations.firstFailure (dates h events) horizon test = some t at eq
    simp only [eq,test,decide_eq_false_iff_not] at spec
    exact spec.2

private def exampleFile : File 2 := {
  multiple := by decide,face := 10,grounds := {solidarityByLawOrContract := true},
  events := [(⟨1,0⟩,.satisfied 0 4),(⟨3,0⟩,.satisfied 0 4)],
  facts := fun _ => ⟨True,False,False⟩,commonDefence := False,shares := Division.equal 2 5}

private def earlyTransfer : List (Transfer 2 2) := [⟨0,1,2,⟨2,0⟩⟩]

theorem final_cut_misses_transfer :
    checkThrough exampleFile earlyTransfer ⟨1,0⟩ = true ∧
    checkThrough exampleFile earlyTransfer ⟨3,0⟩ = false ∧
    supported exampleFile earlyTransfer ⟨3,0⟩ ∧
    checkThrough exampleFile [⟨0,1,2,⟨3,0⟩⟩] ⟨3,0⟩ = true := by
  exact ⟨rfl,rfl,by decide,rfl⟩

theorem earliest_mismatch_example :
    firstFailure exampleFile earlyTransfer ⟨3,0⟩ = some ⟨2,0⟩ ∧
    firstFailure exampleFile [⟨0,1,2,⟨3,0⟩⟩] ⟨3,0⟩ = none := ⟨rfl,rfl⟩

end Obligations.Audit.RecourseTimeline
