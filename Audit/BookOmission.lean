import Audit.BookExchange
import Audit.ConditionalConsistency
import Audit.UnilateralConsistency
import Audit.BookProfile

namespace Obligations.Audit.BookOmission
open Consistency Composition ConditionalPerformance PerformanceTerm UnilateralExercise
variable {P : Type}

structure Clause where
  records : List AbsenceFinding
  allowance : Allowance := .immediate
  calendar : Calendar := {}
  business : BusinessRelation := .both
  grant : Grant := {clause := true}
  delivery : Delivery
  proper : Bool := true
  breach : Bool := false

variable (l : BookDeposit.Ledger P) (c : Clause) (full : Bool) (day : Nat)

def trigger : Trigger := ⟨if full then some l.cut.day else none,none⟩
def test := omissionAt l.cut.day (trigger l full) c.records day
def status := (test l c full day).status day
def complete := c.records.any (fun f => f.availableOn ≤ day && l.cut.day ≤ f.coversThrough)
def assessment : Assessment ConditionalConsistency.History Unit :=
  ⟨⟨trigger l full,l.cut.day,c.records,c.allowance,c.calendar⟩,⟨day,0⟩,⟨day,0⟩,()⟩

theorem status_read (mature : l.cut.day ≤ day) :
    status l c full day = if full then .failed else
      if complete l c day then .met l.cut.day else .evidenceMissing := by
  have act : (trigger l full).dateAsOf day = if full then some l.cut.day else none := by
    cases full
    · rfl
    · change (if l.cut.day ≤ day then some l.cut.day else none) = some l.cut.day
      rw [if_pos mature]
  unfold status test omissionAt
  change (Condition.omission l.cut.day (trigger l full)
    (if complete l c day then some l.cut.day else none)).status day = _
  cases full <;> cases h : complete l c day <;>
    simp [Condition.status,act,Nat.not_lt.mpr mature,h,Option.any]

def conditionLaw :=
  Witness ConditionalConsistency.model (assessment l c full day)
    (status l c full day,c.allowance,c.calendar) ∧
  status l c full day = if full then .failed else
      if complete l c day then .met l.cut.day else .evidenceMissing

theorem condition_read (mature : l.cut.day ≤ day) : conditionLaw l c full day := by
  obtain ⟨r,w⟩ := ConditionalConsistency.conditional_realizable (assessment l c full day)
    (by simp [ConditionalConsistency.model,assessment,Surety.Moment.before])
  have eq : status l c full day = r.1 := w.2 () () (.status _) rfl
  have rest : r.2 = (c.allowance,c.calendar) := w.1.1
  have same : r = (status l c full day,c.allowance,c.calendar) := by
    rw [eq,← rest]
  exact ⟨same ▸ w,status_read l c full day mature⟩

/-- Условие касается отдельного права на изменение будущих поставок.
Текущая цена не меняется. -/
def agreement : Agreement P Unit := ⟨l.contract,l.seller,l.buyer,c.business,fun _ => c.grant⟩
def notice : Notice (agreement l c) := ⟨(),c.delivery,c.proper,c.breach⟩

def exercise := exerciseDay (test l c full day) (agreement l c) (notice l c) day

def eligible : Bool :=
  status l c full day == .met l.cut.day &&
    c.delivery.day.any (fun t => l.cut.day ≤ t)

def qualified : Notice (agreement l c) :=
  {notice l c with exerciseOtherwiseProper := c.proper && eligible l c full day}

variable (profile : BookReadings.Profile)
def check : Assessment (UnilateralConsistency.History P Unit) UnilateralConsistency.Reading :=
  ⟨⟨agreement l c,qualified l c full day⟩,⟨day,0⟩,⟨day,0⟩,
    if profile.notice54 then .plenum54 else .sarbash⟩

def effect : Except ConditionalPerformance.Issue (Option Nat) :=
  if status l c full day = .evidenceMissing then .error .evidenceMissing
  else .ok (((agreement l c).effectiveDay (qualified l c full day)).bind
    (fun t => if t ≤ day then some t else none))

theorem exercise_read (mature : l.cut.day ≤ day) :
    exercise l c full day = effect l c full day := by
  have st := status_read l c full day mature
  unfold exercise exerciseDay
  cases full <;> cases h : complete l c day <;> simp [h] at st
  all_goals
    unfold status at st
    simp [effect,status,qualified,eligible,notice,st,Agreement.effectiveDay,bind,Option.bind,
      Except.bind,pure,Except.pure]
  all_goals cases (agreement l c).origin () <;> cases c.delivery.day <;>
    simp [Option.any]

  rename_i received
  by_cases onTime : l.cut.day ≤ received <;> cases c.proper <;> simp [onTime]

def decision : Except ConditionalPerformance.Issue (Option Nat × Option Nat) := do
  let effective ← exercise l c full day
  let a := check l c full day profile
  return (effective,UnilateralConsistency.assessedFee a.history day a.reading)

def law :=
  conditionLaw l c full day ∧
  match decision l c full day profile with
  | .error e => e = .evidenceMissing ∧ status l c full day = .evidenceMissing
  | .ok (result,fee) =>
    status l c full day ≠ .evidenceMissing ∧
    Witness UnilateralConsistency.exerciseModel (check l c full day profile) ⟨result.isSome,fee⟩ ∧
    (fee = none ↔ UnilateralConsistency.exerciseModel.gap (check l c full day profile) .payment)

theorem read (mature : l.cut.day ≤ day) : law l c full day profile := by
  refine ⟨condition_read l c full day mature,?_⟩
  unfold decision
  rw [exercise_read l c full day mature]
  unfold effect
  by_cases missing : status l c full day = .evidenceMissing
  · rw [if_pos missing]
    exact ⟨rfl,missing⟩
  · have known := missing
    simp only [if_neg known,bind,Except.bind,pure,Except.pure]
    let a := check l c full day profile
    let fee := UnilateralConsistency.assessedFee a.history day a.reading
    let active := (agreement l c).inEffect (qualified l c full day) day
    have same : (((agreement l c).effectiveDay (qualified l c full day)).bind
        (fun t => if t ≤ day then some t else none)).isSome = active := by
      simp only [active,Agreement.inEffect]
      cases (agreement l c).effectiveDay (qualified l c full day) with
      | none => rfl
      | some t => by_cases yes : t ≤ day <;> simp [yes]
    obtain ⟨out,w⟩ := UnilateralConsistency.exercise_realizable a
      (by simp [a,check,UnilateralConsistency.exerciseModel,Surety.Moment.before])
    have actual : active = out.effective := w.2 () .exercise (.effect _) rfl
    have cost : out.incurred = fee := by
      cases h : fee with
      | some n => exact w.2 () .payment (.fee n) h
      | none =>
        apply w.1.2.2.1.mpr
        rw [← actual]
        change UnilateralConsistency.assessedFee a.history a.cut.day a.reading = none at h
        unfold UnilateralConsistency.assessedFee at h
        cases mode : a.reading <;> simp [mode] at h
        simp [mode]
        exact h
    refine ⟨known,?_,Iff.rfl⟩
    rw [same,actual]
    change Witness UnilateralConsistency.exerciseModel a ⟨out.effective,fee⟩
    rw [← cost]
    exact w

end Obligations.Audit.BookOmission
