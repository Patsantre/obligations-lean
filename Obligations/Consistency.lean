import Obligations.SuretyExtinction

/-! Критерии проверки совместного действия норм. История, идентификаторы
требований, выводы и результат для всего дела задаются предметной моделью.
Пробел в источнике учитывается отдельно от существования допустимого исхода. -/
namespace Obligations.Consistency

structure Assessment (History Reading : Type) where
  history : History
  cut : Surety.Moment
  knownThrough : Surety.Moment
  reading : Reading

structure Model (History Reading Rule Claim Finding Outcome : Type) where
  admissible : Assessment History Reading → Prop
  /-- Допустимая реализация для дела в целом (общий платёж, объём вещи и т. п.). -/
  possible : Assessment History Reading → Outcome → Prop
  derives : Assessment History Reading → Rule → Claim → Finding → Prop
  satisfies : Outcome → Claim → Finding → Prop
  /-- Темы, для которых выбранный источник оставляет вопрос открытым. -/
  gap : Assessment History Reading → Claim → Prop

variable {H R N C F O : Type} (m : Model H R N C F O)

/-- Один исход для всех применимых правил и всех требований той же истории. -/
def JointlyRealizable : Prop :=
  ∀ a, m.admissible a → ∃ o, m.possible a o ∧
    ∀ n c f, m.derives a n c f → m.satisfies o c f

/-- Два вывода об одном требовании на одном срезе совместимы в допустимом исходе. -/
def Compatible : Prop :=
  ∀ a, m.admissible a → ∀ n k c f g, m.derives a n c f → m.derives a k c g →
    ∃ o, m.possible a o ∧ m.satisfies o c f ∧ m.satisfies o c g

theorem joint_implies_compatible (h : JointlyRealizable m) : Compatible m := by
  intro a valid n k c f g hf hg
  obtain ⟨o, possible, all⟩ := h a valid
  exact ⟨o, possible, all n c f hf, all k c g hg⟩

end Obligations.Consistency
