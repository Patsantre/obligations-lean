import Obligations.Consistency
import Obligations.ProperPerformance

namespace Obligations.Audit.ProperPerformanceConsistency
open Consistency ProperPerformance

structure History (Issue Rule Tender : Type) where
  standards : Standards Issue Rule Tender
  tender : Tender

inductive Verdict where
  | proper | improper | undetermined

variable {I R T : Type}

/-- Полнота переданного набора стандартов по всем рассматриваемым вопросам. -/
def Covered (s : Standards I R T) : Prop :=
  ∀ i, ∃ r, s.primary i r ∨ s.supplementary i r

/-- Независимая проверка предложения по каждому из двух видов источников. -/
def MeetsSources (h : History I R T) : Prop :=
  (∀ i r, h.standards.primary i r → h.standards.meets h.tender r) ∧
  (∀ i, (¬ ∃ b, h.standards.primary i b) →
    ∀ r, h.standards.supplementary i r → h.standards.meets h.tender r)

theorem meetsSources_iff (h : History I R T) :
    MeetsSources h ↔ h.standards.Proper h.tender := by
  constructor
  · intro ⟨direct, supplemental⟩ i r governs
    rcases governs with primary | ⟨absent, secondary⟩
    · exact direct i r primary
    · exact supplemental i absent r secondary
  · intro meets
    exact ⟨fun i r p => meets i r (Or.inl p),
      fun i absent r p => meets i r (Or.inr ⟨absent,p⟩)⟩

/-- Реконструкция для аудита: если стандарт по вопросу отсутствует,
для положительной оценки недостаточно выполнения остальных требований.
Уже установленное нарушение сохраняет силу при таком пробеле. -/
def performance : Model (History I R T) Unit Verdict Unit Verdict Verdict where
  admissible a := a.knownThrough.before a.cut = false
  possible a v := match v with
    | .proper => Covered a.history.standards ∧ MeetsSources a.history
    | .improper => ¬ MeetsSources a.history
    | .undetermined => ¬ Covered a.history.standards ∧ MeetsSources a.history
  derives a rule _ f := rule = f ∧ match rule with
    | .proper => Covered a.history.standards ∧ a.history.standards.Proper a.history.tender
    | .improper => ∃ i r, a.history.standards.Governs i r ∧
        ¬ a.history.standards.meets a.history.tender r
    | .undetermined => ¬ Covered a.history.standards ∧ a.history.standards.Proper a.history.tender
  satisfies o _ f := o = f
  gap a _ := ¬ Covered a.history.standards

theorem performance_hasVerdict (a : Assessment (History I R T) Unit) :
    ∃ v, performance.derives a v () v := by
  by_cases meets : a.history.standards.Proper a.history.tender
  · by_cases covered : Covered a.history.standards
    · exact ⟨.proper, rfl, covered, meets⟩
    · exact ⟨.undetermined, rfl, covered, meets⟩
  · refine ⟨.improper, rfl, ?_⟩
    apply Classical.byContradiction
    intro noWitness
    apply meets
    intro i r governs
    exact Classical.byContradiction (fun unmet => noWitness ⟨i,r,governs,unmet⟩)

theorem performance_realizable : JointlyRealizable (performance (I := I) (R := R) (T := T)) := by
  intro a _
  let h := a.history
  have mismatch (bad : ∃ i r, h.standards.Governs i r ∧ ¬ h.standards.meets h.tender r) :
      ¬ h.standards.Proper h.tender := by
    obtain ⟨i,r,governs,unmet⟩ := bad
    exact oneUnmetRequirement _ i r _ governs unmet
  by_cases meets : h.standards.Proper h.tender
  · have sources := (meetsSources_iff h).mpr meets
    by_cases covered : Covered h.standards
    · refine ⟨.proper, ⟨covered,sources⟩, ?_⟩
      intro rule _ f ⟨rfl, proof⟩
      cases rule with
      | proper => rfl
      | improper => exact (mismatch proof meets).elim
      | undetermined => exact (proof.1 covered).elim
    · refine ⟨.undetermined, ⟨covered,sources⟩, ?_⟩
      intro rule _ f ⟨rfl, proof⟩
      cases rule with
      | proper => exact (covered proof.1).elim
      | improper => exact (mismatch proof meets).elim
      | undetermined => rfl
  · refine ⟨.improper, fun sources => meets ((meetsSources_iff h).mp sources), ?_⟩
    intro rule _ f ⟨rfl, proof⟩
    cases rule with
    | proper => exact (meets proof.2).elim
    | improper => rfl
    | undetermined => exact (meets proof.2).elim

theorem performance_compatible : Compatible (performance (I := I) (R := R) (T := T)) :=
  joint_implies_compatible _ performance_realizable

end Obligations.Audit.ProperPerformanceConsistency
