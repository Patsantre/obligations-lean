import Audit.BookPriorityFilter
import Obligations.PlaceOfPerformance
namespace Obligations.Audit.BookPriority

open Consistency Composition
inductive Ground where
  | tort | enrichment | corporate | restitution
  deriving DecidableEq

def source : Ground → Origin
  | .tort => .tort
  | .enrichment => .enrichment
  | .corporate => .corporate
  | .restitution => .restitution

def specific : Ground → Level
  | .tort => .tort
  | .enrichment => .enrichment
  | .corporate => .corporate
  | .restitution => .restitution

/-- Известные предпосылки одного вопроса. Вариант с неизвестными
данными задаётся через Status.unknown в search. -/
noncomputable def branch (g : Ground) (special nature : Prop) : Result := by
  letI := Classical.propDecidable
  exact search (fun l => if l = .obligations then
      if nature then .excluded else .applicable
    else if special then .applicable else .absent) (route (source g))

theorem resolve_branch (g : Ground) (s n : Prop) :
    branch g s n = (by
      letI := Classical.propDecidable
      exact if s then Result.chosen (specific g) else
        if n then Result.excluded .obligations else Result.chosen .obligations) := by
  cases g <;> by_cases hs : s <;> by_cases hn : n <;>
    simp [branch,search,route,source,specific,hs,hn]

theorem applies (g : Ground) (s n : Prop) :
    branch g s n = .chosen .obligations ↔ ¬s ∧ ¬n := by
  rw [resolve_branch]
  cases g <;> by_cases hs : s <;> by_cases hn : n <;> simp [specific,hs,hn]

open PlaceOfPerformance
noncomputable def tortPlace {P A L : Type} (s n : Prop) (duty : Obligation P A)
    (address : P → L) (kind : Kind L) (override : Option (PlaceOfPerformance.Source × L)) :=
  if branch .tort s n = .chosen .obligations then some (initialPlace duty address kind override)
  else none

theorem place_exact {P A L : Type} (s n : Prop) (duty : Obligation P A)
    (address : P → L) (kind : Kind L) (override : Option (PlaceOfPerformance.Source × L)) (l : L) :
    tortPlace s n duty address kind override = some l ↔
      (¬s ∧ ¬n) ∧ initialPlace duty address kind override = l := by
  unfold tortPlace
  split <;> simp_all [applies]

noncomputable def corporate (s n : Prop) {P K : Type} [DecidableEq K] :=
  general (PenaltyConsistency.model (K := K) (P := P)) (fun _ => branch .corporate s n)

theorem corporate_joint (s n : Prop) {P K : Type} [DecidableEq K] :
    JointlyRealizable (corporate s n (K := K) (P := P)) :=
  filtered _ _ PenaltyConsistency.penalty_realizable

/-- Условие допустимости примера с отступным проверяется отдельно
от применимости общих положений к реституции. -/
noncomputable def accordSource (s n third publicHarm : Prop) : Result := by
  letI := Classical.propDecidable
  exact if branch .restitution s n = .chosen .obligations ∧ (third ∨ publicHarm)
    then .excluded .obligations else branch .restitution s n

theorem accord_allowed (s n third publicHarm : Prop) :
    accordSource s n third publicHarm = .chosen .obligations ↔
      (¬s ∧ ¬n) ∧ ¬third ∧ ¬publicHarm := by
  unfold accordSource
  by_cases h : branch .restitution s n = .chosen .obligations
  · have a := (applies _ _ _).mp h
    by_cases bad : third ∨ publicHarm
    · rw [if_pos ⟨h,bad⟩]
      simp only [a, true_and,← not_or,bad]; simp
    · rw [if_neg (fun x => bad x.2)]
      exact iff_of_true h ⟨a,not_or.mp bad⟩
  have no := mt (applies _ _ _).mpr h
  simp [h,no]

theorem accord_joint (s n third publicHarm : Prop) :
    JointlyRealizable (general AccordDischargeConsistency.model
      (fun _ => accordSource s n third publicHarm)) :=
  filtered _ _ AccordDischargeConsistency.accord_realizable

end Obligations.Audit.BookPriority
