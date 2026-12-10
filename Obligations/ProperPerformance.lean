import Obligations.DatedDuty

/-! Сарбаш, гл. 2, § 1, с. 37–38. Для каждого вопроса об исполнении
(срок, место, качество и др.) юрист определяет действующие условия обязательства,
требования закона и иных правовых актов. Обычай и иные обычно предъявляемые
требования восполняют пробел по соответствующему вопросу. -/

namespace Obligations.ProperPerformance

structure Standards (Issue Rule Tender : Type) where
  primary : Issue → Rule → Prop
  supplementary : Issue → Rule → Prop
  meets : Tender → Rule → Prop

variable {Issue Rule Tender : Type} (s : Standards Issue Rule Tender)

def Standards.Governs (i : Issue) (r : Rule) : Prop :=
  s.primary i r ∨ ((¬ ∃ binding, s.primary i binding) ∧ s.supplementary i r)

def Standards.Proper (t : Tender) : Prop :=
  ∀ i r, s.Governs i r → s.meets t r

/-- Если есть действующее основное требование по этому вопросу, дополнительный
источник не позволяет выбрать иной стандарт вместо него. -/
theorem primaryControlsSameIssue (i : Issue) (binding r : Rule) (h : s.primary i binding) :
    s.Governs i r ↔ s.primary i r := by
  constructor
  · intro governs
    rcases governs with direct | fallback
    · exact direct
    · exact (fallback.1 ⟨binding, h⟩).elim
  · exact Or.inl

/-- В отсутствие основного требования по данному вопросу оценка опирается
на квалифицированный для этого вопроса дополнительный источник. -/
theorem fallbackFillsGap (i : Issue) (r : Rule) (gap : ¬ ∃ binding, s.primary i binding) :
    s.Governs i r ↔ s.supplementary i r := by
  exact ⟨fun h => h.elim (fun p => (gap ⟨r, p⟩).elim) And.right,
    fun supp => Or.inr ⟨gap, supp⟩⟩

theorem oneUnmetRequirement (i : Issue) (r : Rule) (t : Tender)
    (governs : s.Governs i r) (unmet : ¬ s.meets t r) : ¬ s.Proper t :=
  fun proper => unmet (proper i r governs)

/-- Числовой пример по с. 37. Фиксируем действующий срок поставки и день
фактической передачи. Принятие товара покупателем не изменяет дату передачи. -/
def deadlineStandard (due : Nat) : Standards Unit Unit PerformanceEvent where
  primary := fun _ _ => True
  supplementary := fun _ _ => False
  meets := fun t _ => t.day ≤ due

theorem acceptingLateGoodsDoesNotCureDelay (due delivered : Nat) (late : due < delivered) :
    ¬ (deadlineStandard due).Proper ⟨delivered, true⟩ := by
  apply oneUnmetRequirement (deadlineStandard due) () () ⟨delivered, true⟩ (Or.inl trivial)
  exact Nat.not_le_of_lt late

/-- Своевременность полного исполнения по истории данной обязанности. -/
def Timely {Party Act : Type} (d : DatedDuty Party Act) : Prop :=
  match d.history with
  | .pending => False
  | .fulfilled event => (deadlineStandard d.dueDay).Proper event

end Obligations.ProperPerformance
