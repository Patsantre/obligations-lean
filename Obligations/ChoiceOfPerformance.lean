/-! Сарбаш, §§ 4–5, с. 29–31; гл. 2, §§ 16–17, с. 86–89.
Performance обозначает конкретное действие или воздержание. Рассматриваем
определение предмета исполнения. Вопрос о прекращении долга исполнением решается отдельно. -/

namespace Obligations.ChoiceOfPerformance

inductive Holder where
  | debtor
  | creditor
  | thirdParty
  deriving DecidableEq

inductive Initiative where
  | choiceBy (holder : Holder)
  | creditorDemands
  | debtorPerforms
  deriving DecidableEq

/-- Какое действие предусмотрено ст. 320, если выбор в срок так и не сделан,
в том числе путём исполнения? -/
def remedyForMissedChoice : Holder → Initiative
  | .debtor => .creditorDemands
  | .creditor | .thirdParty => .debtorPerforms

structure Alternative (Performance : Type) where
  available : Performance → Prop
  multiple : ∃ a b, a ≠ b ∧ available a ∧ available b
  holder : Holder := .debtor

inductive ChoiceStage (Performance : Type) where
  | awaitingChoice
  | deadlineMissed
  | fixed (selected : Performance)

/-- Истёк установленный срок выбора. Ранее сделанный выбор сохраняется. -/
def afterChoiceDeadline {P : Type} : ChoiceStage P → ChoiceStage P
  | .awaitingChoice | .deadlineMissed => .deadlineMissed
  | .fixed p => .fixed p

/-- Обе открытые стадии означают, что выбор пока не сделан. Для выбора действием
предполагаем, что это действие имеет юридический эффект выбора. -/
inductive Fixes {P : Type} (a : Alternative P) : ChoiceStage P → Initiative → ChoiceStage P → Prop where
  | inTime {p : P} (allowed : a.available p) :
      Fixes a .awaitingChoice (.choiceBy a.holder) (.fixed p)
  | afterDeadline {p : P} (allowed : a.available p) :
      Fixes a .deadlineMissed (remedyForMissedChoice a.holder) (.fixed p)

theorem timelyChoice_iff {P : Type} (a : Alternative P) (who : Holder) (p : P) :
    Fixes a .awaitingChoice (.choiceBy who) (.fixed p) ↔ who = a.holder ∧ a.available p := by
  constructor
  · intro choice
    cases choice with
    | inTime allowed => exact ⟨rfl, allowed⟩
  · rintro ⟨rfl, allowed⟩
    exact .inTime allowed

/-- Один управомоченный выбор фиксирует единственное исполнение. Из этой стадии
повторного выбора по прежней альтернативе уже нет, даже при наступлении срока. -/
theorem fixedMeansNoFurtherChoice {P : Type} {a : Alternative P} {start result : ChoiceStage P}
    {first : Initiative} (effective : Fixes a start first result) (again : Initiative) (next : ChoiceStage P) :
    ¬ Fixes a result again next ∧ ¬ Fixes a (afterChoiceDeadline result) again next := by
  cases effective <;> constructor <;> intro repeated <;> cases repeated

theorem overdueChoice_iff {P : Type} (a : Alternative P) (initiative : Initiative) (p : P) :
    Fixes a .deadlineMissed initiative (.fixed p) ↔
      initiative = remedyForMissedChoice a.holder ∧ a.available p := by
  constructor
  · intro choice
    cases choice with
    | afterDeadline allowed => exact ⟨rfl, allowed⟩
  · rintro ⟨rfl, allowed⟩
    exact .afterDeadline allowed

/-- Если просрочили выбор кредитор или назначенное третье лицо,
должник может исполнить один из согласованных вариантов по своему выбору. -/
theorem debtorPerformsOnOthersDelay {P : Type} (a : Alternative P) (p : P)
    (other : a.holder = .creditor ∨ a.holder = .thirdParty) (allowed : a.available p) :
    Fixes a .deadlineMissed .debtorPerforms (.fixed p) := by
  apply (overdueChoice_iff ..).mpr
  constructor
  · rcases other with h | h <;> simp [h, remedyForMissedChoice]
  · exact allowed

structure Facultative (Performance : Type) where
  main : Performance
  substitute : Performance
  distinct : main ≠ substitute

/-- Для сравнения записываем те же два предоставления как альтернативу.
По умолчанию первоначальный выбор принадлежит должнику. -/
def asTwoAlternatives {P : Type} (f : Facultative P) : Alternative P where
  available p := p = f.main ∨ p = f.substitute
  multiple := ⟨f.main, f.substitute, f.distinct, Or.inl rfl, Or.inr rfl⟩

inductive FacultativeStage where
  | nothingBegunAtDeadline
  | substituteBegunByDebtor
  | properSubstituteTenderedByDebtor

/-- Требование на основании п. 1 ст. 320.1 в разобранных у автора ситуациях. -/
def DemandUnder320_1 {P : Type} (f : Facultative P) (stage : FacultativeStage) (p : P) : Prop :=
  stage = .nothingBegunAtDeadline ∧ p = f.main

/-- Предложение замены уже квалифицировано как надлежащее осуществление
должником права по условиям обязательства. Учитывается возражение о виде исполнения. -/
def MustAcceptAsSubstitute {P : Type} (f : Facultative P) (stage : FacultativeStage) (p : P) : Prop :=
  stage = .properSubstituteTenderedByDebtor ∧ p = f.substitute

theorem facultativeOutcomes {P : Type} (f : Facultative P) :
    DemandUnder320_1 f .nothingBegunAtDeadline f.main ∧
    ¬ DemandUnder320_1 f .substituteBegunByDebtor f.main ∧
    MustAcceptAsSubstitute f .properSubstituteTenderedByDebtor f.substitute := by
  simp [DemandUnder320_1, MustAcceptAsSubstitute]

/-- Сопоставляем одни и те же виды исполнения при разных условиях. Должник пропустил
срок выбора по альтернативному обязательству либо к сроку не приступил ни к одному
исполнению по факультативному. Самостоятельно потребовать запасное кредитор может
в первом казусе, когда оно входит в альтернативу. -/
theorem differentDemandsAfterDelay {P : Type} (f : Facultative P) :
    Fixes (asTwoAlternatives f) .deadlineMissed .creditorDemands (.fixed f.substitute) ∧
    ¬ DemandUnder320_1 f .nothingBegunAtDeadline f.substitute := by
  constructor
  · exact Fixes.afterDeadline (a := asTwoAlternatives f) (Or.inr rfl)
  · exact fun demand => f.distinct demand.2.symm

end Obligations.ChoiceOfPerformance
