import Obligations.Consistency

namespace Obligations.Audit.ConsistencyCriteria
open Consistency

-- Три проверки самого критерия. Значения — условные суммы для одного требования.
private def alternatives (disputed : Bool) : Model Unit Unit Bool Unit Nat Nat where
  admissible _ := True
  possible _ o := o = 60 ∨ o = 80
  derives _ n _ f := if disputed then f = (if n then 80 else 60) else False
  satisfies o _ f := o = f
  gap _ _ := False

private def point : Assessment Unit Unit := ⟨(), ⟨1,0⟩, ⟨1,0⟩, ()⟩

example : ¬ Compatible (alternatives true) := by
  intro h
  obtain ⟨o, _, left, right⟩ := h point trivial false true () 60 80 rfl rfl
  change o = 60 at left
  change o = 80 at right
  omega

example : JointlyRealizable (alternatives false) ∧
    (alternatives false).possible point 60 ∧ (alternatives false).possible point 80 := by
  refine ⟨?_, Or.inl rfl, Or.inr rfl⟩
  intro _ _
  exact ⟨60, Or.inl rfl, fun _ _ _ h => False.elim h⟩

-- Метка пробела сама по себе не поставляет свидетель существования исхода.
private def unmodeled : Model Unit Unit Bool Unit Nat Nat :=
  {alternatives false with gap := fun _ _ => True, possible := fun _ _ => False}

example : unmodeled.gap point () ∧ ¬ JointlyRealizable unmodeled := by
  refine ⟨trivial, fun h => ?_⟩
  obtain ⟨_, impossible, _⟩ := h point trivial
  exact impossible

-- Любая пара запретов совместима, но все три исключают все три исхода.
private inductive Candidate where | a | b | c deriving DecidableEq
private def vetoes : Model Unit Unit Candidate Unit Candidate Candidate where
  admissible _ := True
  possible _ _ := True
  derives _ rule _ veto := rule = veto
  satisfies outcome _ veto := outcome ≠ veto
  gap _ _ := False

example : Compatible vetoes ∧ ¬ JointlyRealizable vetoes := by
  constructor
  · intro _ _ n k _ f g hf hg
    change n = f at hf
    change k = g at hg
    subst f
    subst g
    change ∃ o : Candidate, True ∧ o ≠ n ∧ o ≠ k
    cases n <;> cases k <;> first
      | exact ⟨.a, trivial, by decide, by decide⟩
      | exact ⟨.b, trivial, by decide, by decide⟩
      | exact ⟨.c, trivial, by decide, by decide⟩
  · intro h
    obtain ⟨outcome, _, respects⟩ := h point trivial
    exact respects outcome () outcome rfl rfl
end Obligations.Audit.ConsistencyCriteria
