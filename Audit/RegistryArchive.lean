import Audit.DocumentArchive
import Audit.RegistryWitness

namespace Obligations.Audit.RegistryArchive
open Consistency Composition LocalVariants ParagraphFields RegistrySearch DocumentArchive
open Surety (Moment)

variable {A R I K : Type} {V : K → Type}
  (old : List SettlementSeries.Receipt) (uses : I → Use (List (Line A)) R K V)
  (dates : I → Moment) (a : Assessment (List (Line A)) R)

/-- Каждый вывод видит свой срез единого архива при общей трактовке.
Момент осведомлённости сохраняется. -/
def atDate (t : Moment) : Assessment (List (Line A)) R :=
  {a with history := batch a.history t,cut := t}

def prepared (t : Moment) : Assessment (List (Line A)) R :=
  {a with history := visible (batch a.history a.cut) t,cut := t}

def dated (i : I) : Use (List (Line A)) R K V :=
  {uses i with
    applies := fun b => b.cut.before (dates i) = false ∧ (uses i).applies (prepared b (dates i))
    inputs := fun b => (uses i).inputs (prepared b (dates i))}

def Clean := a.knownThrough.before a.cut = false ∧ Valid old a.history a.cut

def Ready := ∀ i, a.cut.before (dates i) = false →
  validUse (uses i) (atDate a (dates i))

def model := RegistryModel.model (dated uses dates)
  (fun t => Clean old t ∧ Ready uses dates t)

theorem projection (h : Clean old a) (t : Moment) (le : a.cut.before t = false) :
    prepared a t = atDate a t := by
  unfold prepared atDate
  rw [DocumentArchive.snapshot old a.history a.cut h.2 t le]

theorem valid (clean : Clean old a) (ready : Ready uses dates a) (i : I) :
    validUse (dated uses dates i) a := by
  rintro ⟨le,onDate⟩
  have eq := projection old a clean (dates i) le
  have v := ready i le
  rw [← eq] at v
  exact v onDate

def Common (o : Outcome K V) (t : Moment) :=
  ∀ i, t.before (dates i) = false → accepts (uses i) (atDate a (dates i)) o

theorem common_iff (clean : Clean old a) (o : Outcome K V) :
    (∃ locals, Witness (model old uses dates) a (o,locals)) ↔ Common uses dates a o a.cut := by
  rw [model,RegistryModel.witness_iff]
  constructor
  · intro all i le
    rw [← projection old a clean _ le]
    exact fun active => all i ⟨le,active⟩
  · intro all i
    rintro ⟨le,active⟩
    have accept := all i le
    rw [← projection old a clean _ le] at accept
    exact accept active

theorem allCuts (clean : Clean old a) (o : Outcome K V) :
    (∃ locals, Witness (model old uses dates) a (o,locals)) ↔
      ∀ t, a.cut.before t = false → Common uses dates a o t := by
  rw [common_iff old uses dates a clean o]
  constructor
  · intro all t le i prior
    exact all i (by simp [Moment.before] at le prior ⊢; omega)
  · intro all
    exact all a.cut (by simp [Moment.before])

theorem gap (clean : Clean old a) (i : I) (claim : (RegistryModel.source uses i).Claim) :
    (model old uses dates).gap a ⟨i,claim⟩ ↔ a.cut.before (dates i) = false ∧
      (uses i).applies (atDate a (dates i)) ∧
      (RegistryModel.source uses i).model.gap ((uses i).inputs (atDate a (dates i))) claim := by
  change ((_ ∧ (uses i).applies (prepared a (dates i))) ∧
    (RegistryModel.source uses i).model.gap ((uses i).inputs (prepared a (dates i))) claim) ↔ _
  rw [and_assoc]
  exact and_congr_right fun le => by rw [projection old a clean _ le]

variable [DecidableEq A] [DecidableEq I] [∀ k, DecidableEq (V k)]
  [∀ i, Decidable ((dated uses dates i).applies a)]
  (ids : List I) (keys : List K) (input : ∀ i, Evidence (dated uses dates i) a)

def solve :=
  if !a.knownThrough.before a.cut && DocumentArchive.check old a.history a.cut then
    RegistryWitness.solve keys a (dated uses dates) ids input
  else none

variable (fallback : Outcome K V) (cover : ∀ i, i ∈ ids) (fields : ∀ k, k ∈ keys)
  (ready : Ready uses dates a)

theorem found :
    (solve old uses dates a ids keys input).isSome = true ↔ Clean old a ∧
      ∃ o, ∀ t, a.cut.before t = false → Common uses dates a o t := by
  have gate : (!a.knownThrough.before a.cut && DocumentArchive.check old a.history a.cut) = true ↔
      Clean old a := by simp [Clean,DocumentArchive.check_iff]
  unfold solve
  split
  · rename_i h
    have clean := gate.mp h
    rw [and_iff_right clean,RegistryWitness.agrees,
      RegistrySearch.check_iff _ _ _ _ fallback cover fields (valid old uses dates a clean ready) input
        (fun t => Clean old t ∧ Ready uses dates t)]
    constructor
    · rintro ⟨⟨o,locals⟩,w⟩
      exact ⟨o,(allCuts old uses dates a clean o).mp ⟨locals,w⟩⟩
    · rintro ⟨o,w⟩
      obtain ⟨locals,v⟩ := (allCuts old uses dates a clean o).mpr w
      exact ⟨(o,locals),v⟩
  · rename_i h
    exact iff_of_false (by intro h; contradiction) (fun p => h (gate.mpr p.1))

theorem retained (data) (hit : solve old uses dates a ids keys input = some data) :
    Clean old a ∧ RegistryWitness.Verified a (dated uses dates) data ∧
    ∀ i, a.cut.before (dates i) = false → (uses i).applies (atDate a (dates i)) →
      ∃ x, data.answers i = some x ∧
        Witness (RegistryModel.source uses i).model ((uses i).inputs (atDate a (dates i))) x ∧
        extendsReport (PathWitness.complete fallback data.report) ((uses i).encode x) := by
  have clean := ((found old uses dates a ids keys input fallback cover fields ready).mp
    (by rw [hit]; rfl)).1
  unfold solve at hit
  split at hit
  · have cert := RegistryWitness.verified keys a (dated uses dates) ids input fallback cover fields
      (valid old uses dates a clean ready) data hit
    refine ⟨clean,cert,?_⟩
    intro i le
    rw [← projection old a clean _ le]
    intro active
    exact RegistryModel.projection _ _ _ _ (cert.1 fallback (fun _ => True)) i ⟨le,active⟩
  · contradiction

end Obligations.Audit.RegistryArchive
