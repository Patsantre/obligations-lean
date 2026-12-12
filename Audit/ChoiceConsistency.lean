import Obligations.FacultativeTiming
import Obligations.Consistency

namespace Obligations.Audit.ChoiceConsistency
open Consistency ChoiceOfPerformance

structure Declaration (P : Type) where
  agreement : Alternative P
  stage : ChoiceStage P
  actor : Initiative
  selected : P

/-- Полномочие на конкретное волеизъявление. Для уже сделанного выбора
сохраняется ранее определённый предмет. -/
private def authorized (d : Declaration P) : Prop :=
  d.agreement.available d.selected ∧ match d.stage with
    | .awaitingChoice => d.actor = .choiceBy d.agreement.holder
    | .deadlineMissed => d.actor = remedyForMissedChoice d.agreement.holder
    | .fixed _ => False

private theorem fixes_iff (d : Declaration P) :
    Fixes d.agreement d.stage d.actor (.fixed d.selected) ↔ authorized d := by
  obtain ⟨a, stage, actor, p⟩ := d
  cases stage with
  | fixed old =>
    constructor
    · intro h; cases h
    · intro h; exact h.2.elim
  | awaitingChoice =>
    change Fixes a .awaitingChoice actor (.fixed p) ↔ a.available p ∧ actor = .choiceBy a.holder
    constructor
    · intro h; cases h with | inTime allowed => exact ⟨allowed,rfl⟩
    · rintro ⟨allowed,rfl⟩; exact .inTime allowed
  | deadlineMissed =>
    change Fixes a .deadlineMissed actor (.fixed p) ↔ a.available p ∧ actor = remedyForMissedChoice a.holder
    constructor
    · intro h; cases h with | afterDeadline allowed => exact ⟨allowed,rfl⟩
    · rintro ⟨allowed,rfl⟩; exact .afterDeadline allowed

private def previous : ChoiceStage P → Option P
  | .fixed p => some p
  | _ => none

def alternative (P : Type) : Model (Declaration P) Unit Bool Unit (Option P) (Option P) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := (authorized a.history ∧ o = some a.history.selected) ∨
    (¬ authorized a.history ∧ o = previous a.history.stage)
  derives a effective _ result :=
    let d := a.history
    let fixes := Fixes d.agreement d.stage d.actor (.fixed d.selected)
    if effective then fixes ∧ result = some d.selected
    else ¬ fixes ∧ result = previous d.stage
  satisfies o _ answer := o = answer
  gap _ _ := False

theorem alternative_realizable (P : Type) : JointlyRealizable (alternative P) := by
  intro a _
  by_cases authorizedNow : authorized a.history
  · refine ⟨some a.history.selected, Or.inl ⟨authorizedNow, rfl⟩, ?_⟩
    intro rule _ result h
    cases rule with
    | false => exact (h.1 ((fixes_iff _).2 authorizedNow)).elim
    | true => exact h.2.symm
  · refine ⟨previous a.history.stage, Or.inr ⟨authorizedNow,rfl⟩, ?_⟩
    intro rule _ result h
    cases rule with
    | false => exact h.2.symm
    | true => exact (authorizedNow ((fixes_iff _).1 h.1)).elim

theorem alternative_compatible (P : Type) : Compatible (alternative P) :=
  joint_implies_compatible _ (alternative_realizable P)
section
open ChoiceTiming PerformanceTerm FacultativeTiming

structure Inaction (Act : Type) where
  terms : Facultative (Content Act)
  due : Term
  calendar : Calendar
  choiceLimit : Deadline .debtor

private def overdue (h : Inaction Act) (day : Nat) : Prop :=
  ∃ w, h.due.schedule h.calendar day = .determined w ∧ w.last < day

/-- Ничего не предложено и не исполнено. Предмет требования при просрочке
сопоставляется с общим правилом о факультативном предоставлении. -/
def facultative (Act : Type) : Model (Inaction Act) Unit Bool (Content Act) Bool (Option (Content Act)) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := (overdue a.history a.cut.day ∧ o = some a.history.terms.main) ∨
    (¬ overdue a.history a.cut.day ∧ o = none)
  derives a general p answer :=
    let h := a.history
    answer = true ↔ if general then overdue h a.cut.day ∧ DemandUnder320_1 h.terms .nothingBegunAtDeadline p
      else MayDemandAfterInaction h.terms .principalWithSubstitute h.choiceLimit h.due h.calendar a.cut.day p
  satisfies o p answer := answer = true ↔ o = some p
  gap _ _ := False

theorem facultative_realizable (Act : Type) : JointlyRealizable (facultative Act) := by
  intro a _
  by_cases late : overdue a.history a.cut.day
  · refine ⟨some a.history.terms.main, Or.inl ⟨late, rfl⟩, ?_⟩
    intro general p answer derived
    unfold overdue at late
    change answer = true ↔ some a.history.terms.main = some p
    rw [Option.some.injEq, eq_comm (a := a.history.terms.main) (b := p)]
    cases general <;> simpa [facultative, MayDemandAfterInaction, DemandUnder320_1,
      overdue, late] using derived
  · refine ⟨none, Or.inr ⟨late, rfl⟩, ?_⟩
    intro general p answer derived
    unfold overdue at late
    cases general <;> simpa [facultative, MayDemandAfterInaction, overdue, late] using derived

theorem facultative_compatible (Act : Type) : Compatible (facultative Act) :=
  joint_implies_compatible _ (facultative_realizable Act)
end
end Obligations.Audit.ChoiceConsistency
