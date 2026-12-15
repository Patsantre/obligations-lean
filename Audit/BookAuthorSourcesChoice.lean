import Audit.BookAuthorSourcesBase
namespace Obligations.Audit.BookAuthorSources
open ChoiceOfPerformance BookRemedies BookElection BookFill BookFill.ChargeTests BookCoercion
open PerformanceInKind BookReadings
variable {Party : Type} (f : BookElection.File Party)
local notation "Item" => Content Act

/-- Только сообщения после пропуска срока, в отсутствие более раннего выбора. -/
def successor : Alternative Item := { options f with holder := .creditor }

instance : DecidablePred (successor f).available := fun p => by
  change Decidable (p = (pair f).main ∨ p = (pair f).substitute)
  infer_instance

theorem firstLate (ns : List (Notice Item)) (p : Item) :
    first (successor f) ns = some p ↔ ∃ pre n post, ns = pre ++ n :: post ∧
      (∀ m ∈ pre, ¬ eligible (successor f) m) ∧ n.delivered = true ∧ n.item = p ∧
      n.actor = .creditor ∧ Fixes (options f) .deadlineMissed .creditorDemands (.fixed p) := by
  rw [first_exact]
  simp only [timelyChoice_iff,overdueChoice_iff]
  simp [successor,options,asTwoAlternatives,remedyForMissedChoice]

def requestWork : Notice Item := ⟨.creditor,(pair f).substitute,true⟩

theorem chosen (pre post : List (Notice Item)) (skip : ∀ m ∈ pre, ¬ eligible (successor f) m) :
    first (successor f) (pre ++ requestWork f :: post) = some (pair f).substitute ∧
    alternativeLaw f (pair f).substitute ∧
    ¬ DemandUnder320_1 (pair f) .nothingBegunAtDeadline (pair f).substitute := by
  have ok : (options f).available (pair f).substitute := .inr rfl
  exact ⟨(firstLate f _ _).mpr ⟨pre,requestWork f,post,rfl,skip,rfl,rfl,rfl,.afterDeadline ok⟩,
    fixes f _ ok,fun h => (pair f).distinct h.2.symm⟩

variable (mode : BookCoercion.Reading) (y : Block.values (workBlock String))
set_option quotPrecheck false
local notation "FileD" => (job mode).file

def finalWork :=
  checkedWork mode y ∧
  y .choice = some (pair FileD).substitute ∧ y .substitute = some (pair FileD).main ∧
  (∀ pre post : List (Notice Item), (∀ m ∈ pre, ¬ eligible (successor FileD) m) →
    first (successor FileD) (pre ++ requestWork FileD :: post) = y .choice) ∧
  (∀ p, y .choice = some p → alternativeLaw FileD p ∧
    ¬ DemandUnder320_1 (pair FileD) .nothingBegunAtDeadline p) ∧
  (mode = .author → ∀ r : CourtRecord (BookElection.hearing FileD (job mode).hearing),
    r = .noInKindOrder ∧ ∀ day, r.accrued day = 0)

theorem finalExact (sol : Block.solved ⟨none,.prohibited⟩ sarbash (workBlock String)
    (workSource (job mode)) y) : finalWork mode y ∧ y .court = BookAuthorArchive.fee mode := by
  have w := work_read (job mode) ⟨none,.prohibited⟩ sarbash y (BookCoercion.valid mode) sol
  have h := amounts_exact mode y sol
  refine ⟨⟨h,w.2.1,w.2.2.1,?_,?_,?_⟩,?_⟩
  · intro pre post skip
    exact (chosen FileD pre post skip).1.trans w.2.1.symm
  · intro p hp
    have eq := Option.some.inj (hp.symm.trans w.2.1)
    rw [eq]
    exact (chosen FileD [] [] (by simp)).2
  · intro ha
    subst mode
    exact no_order hypotheticalRepair
  · cases mode <;> exact h.1

end Obligations.Audit.BookAuthorSources
