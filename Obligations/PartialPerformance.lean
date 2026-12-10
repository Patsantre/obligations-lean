/-! Сарбаш, § 2, с. 22–23, и гл. 2, § 5, с. 47–49. Для обязательства из
неосновательного обогащения сначала решаем, применяется ли ст. 311,
затем — как оценить конкретное предложение части исполнения.
В примерах предмет делим, предложено исполнение того же вида и качества. -/

namespace Obligations.PartialPerformance

/-- Количества измерены в одних единицах. due — всё, что причитается сейчас. -/
structure Offer where
  due : Nat
  offered : Nat

def Offer.IsPart (o : Offer) : Prop :=
  0 < o.offered ∧ o.offered < o.due

inductive Source where
  | statute
  | otherLegalAct
  | terms
  | custom
  | nature

structure EnrichmentCase where
  /-- Для разбираемого вопроса установлено иное правило гл. 60. -/
  specialRuleDisplaces : Prop
  /-- Из существа отношений следует исключение общего правила ст. 311. -/
  natureExcludesRule : Prop
  /-- Источник допускает именно эту часть при предложенных условиях. -/
  permits : Source → Offer → Prop

variable (c : EnrichmentCase) (o : Offer)

def EnrichmentCase.Applies311 : Prop :=
  ¬ c.specialRuleDisplaces ∧ ¬ c.natureExcludesRule

/-- Общая часть правила для любого обязательства. Применимость к его основанию
и допустимость именно предложенной части устанавливаются отдельно. -/
structure Rule311 where
  applies : Prop
  permits : Source → Offer → Prop

def Rule311.MayRefuse (r : Rule311) (o : Offer) : Prop :=
  r.applies ∧ o.IsPart ∧ ¬ ∃ src, r.permits src o

def Rule311.MustAccept (r : Rule311) (o : Offer) : Prop :=
  r.applies ∧ o.IsPart ∧ ∃ src, r.permits src o

def EnrichmentCase.rule311 : Rule311 := ⟨c.Applies311, c.permits⟩

/-- Каждый вывод ограничен возражением о неполноте предлагаемого исполнения. -/
def MayRefuseUnder311 : Prop :=
  c.rule311.MayRefuse o

def MustAcceptUnder311 : Prop :=
  c.rule311.MustAccept o

/-- Источник может быть любым из пяти. Разрешение на предложенную часть
исключает отказ по одному лишь мотиву неполноты. -/
theorem permittedPart (applies : c.Applies311) (part : o.IsPart)
    (src : Source) (permission : c.permits src o) :
    MustAcceptUnder311 c o ∧ ¬ MayRefuseUnder311 c o := by
  have allowed : ∃ s, c.permits s o := ⟨src, permission⟩
  exact ⟨⟨applies, part, allowed⟩, fun refusal => refusal.2.2 allowed⟩

/-- Для диспозитивного правила требуется установить отсутствие основания
по каждому источнику. Добровольное принятие части остаётся возможным. -/
theorem mayRefuseWhenNoGround (applies : c.Applies311) (part : o.IsPart)
    (absent : ∀ src, ¬ c.permits src o) : MayRefuseUnder311 c o := by
  refine ⟨applies, part, ?_⟩
  intro allowed
  obtain ⟨src, permission⟩ := allowed
  exact absent src permission

/-- Одно и то же предложение совместимо с противоположными ответами.
В первом примере его допускает обычай, во втором основания отсутствуют. -/
theorem samePartDifferentAnswers (part : o.IsPart) :
    (∃ c, MustAcceptUnder311 c o) ∧ (∃ c, MayRefuseUnder311 c o) := by
  let byCustom : EnrichmentCase := ⟨False, False, fun src offer => src = .custom ∧ offer = o⟩
  let noGround : EnrichmentCase := ⟨False, False, fun _ _ => False⟩
  constructor
  · exact ⟨byCustom, ⟨id, id⟩, part, .custom, rfl, rfl⟩
  · exact ⟨noGround, mayRefuseWhenNoGround noGround o ⟨id, id⟩ part (fun _ => id)⟩

/-- Вытеснение ст. 311 снимает оба вывода именно по этой статье.
Содержание специального правила исследуется отдельно. -/
theorem displacedRuleGivesNeitherResult
    (excluded : c.specialRuleDisplaces ∨ c.natureExcludesRule) :
    ¬ MayRefuseUnder311 c o ∧ ¬ MustAcceptUnder311 c o := by
  have inapplicable : ¬ c.Applies311 := by
    intro applies
    exact excluded.elim applies.1 applies.2
  exact ⟨fun refusal => inapplicable refusal.1, fun acceptance => inapplicable acceptance.1⟩

end Obligations.PartialPerformance
