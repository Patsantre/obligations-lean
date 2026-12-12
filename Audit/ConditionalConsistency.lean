import Obligations.ConditionalPerformance
import Obligations.Consistency

namespace Obligations.Audit.ConditionalConsistency
open ConditionalPerformance PerformanceTerm Consistency

structure History where
  action : Trigger
  last : Nat
  findings : List AbsenceFinding
  allowance : Allowance
  calendar : Calendar

private def condition (h : History) (day : Nat) :=
  omissionAt h.last h.action h.findings day

private def covered (h : History) (day : Nat) : Prop :=
  ∃ f ∈ h.findings, f.availableOn ≤ day ∧ h.last ≤ f.coversThrough

private def timelyAct (h : History) (day : Nat) : Prop :=
  ∃ d, h.action.dateAsOf day = some d ∧ d ≤ h.last

private theorem met_iff (h : History) (day : Nat) :
    (condition h day).status day = .met h.last ↔
      ¬ timelyAct h day ∧ h.last ≤ day ∧ covered h day := by
  cases hd : h.action.dateAsOf day <;>
    simp [condition,omissionAt,Condition.status,hd,Option.any,timelyAct,covered]
  all_goals repeat' split <;> simp_all [Option.any,List.any_eq_true] <;> try omega
  all_goals rename_i eq; exact eq.2 ▸ eq.1

inductive Finding where
  | status (result : Status)
  | period (result : Except ConditionalPerformance.Issue Schedule)

def model : Model History Unit Unit Unit Finding (Status × Allowance × Calendar) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let h := a.history
    let day := a.cut.day
    o.2 = (h.allowance,h.calendar) ∧
    (o.1 = .met h.last ↔ ¬ timelyAct h day ∧ h.last ≤ day ∧ covered h day) ∧
    (o.1 = .failed ↔ timelyAct h day) ∧
    (o.1 = .waiting ↔ ¬ timelyAct h day ∧ day < h.last) ∧
    (o.1 = .evidenceMissing ↔ ¬ timelyAct h day ∧ h.last ≤ day ∧ ¬ covered h day)
  derives a _ _ f := match f with
    | .status s => s = (condition a.history a.cut.day).status a.cut.day
    | .period p => p = ConditionalPerformance.schedule (condition a.history a.cut.day)
        a.history.allowance a.history.calendar a.cut.day
  satisfies o _ f := match f with
    | .status s => s = o.1
    | .period p => p = match o.1 with
      | .met d => .ok (.determined (o.2.1.window o.2.2 d))
      | .waiting => .ok .awaitingEvent
      | .failed => .error .conditionFailed
      | .evidenceMissing => .error .evidenceMissing
  gap _ _ := False

theorem conditional_realizable : JointlyRealizable model := by
  intro a _
  let h := a.history
  let day := a.cut.day
  refine ⟨((condition h day).status day,h.allowance,h.calendar),
    ⟨rfl,met_iff _ _,?_⟩,?_⟩
  · cases hd : h.action.dateAsOf day <;>
      simp [condition,omissionAt,Condition.status,hd,Option.any,timelyAct,covered,h,day] at *
    all_goals repeat' split <;> simp_all [Option.any,List.any_eq_true] <;> try omega
  · intro _ _ f proof
    cases f with
    | status => exact proof
    | period p =>
      change p = ConditionalPerformance.schedule (condition h day) h.allowance h.calendar day at proof
      subst p
      cases st : (condition h day).status day <;>
        simp [model,ConditionalPerformance.schedule,h,day] at * <;> simp [st,h,day] at *

/-- Даже установленное отрицательное условие не придаёт силы заявлению
об отказе, доставленному до окончания предусмотренного периода. -/
theorem exercise_after_condition (h : History) (day received effective : Nat)
    (a : UnilateralExercise.Agreement P A) (notice : UnilateralExercise.Notice a)
    (met : (condition h day).status day = .met h.last)
    (delivered : notice.delivery.day = some received) (valid : a.effectiveDay notice = some effective) :
    exerciseDay (condition h day) a notice day =
      .ok (if h.last ≤ received ∧ effective ≤ day then some effective else none) := by
  simp [exerciseDay,met,delivered,valid,bind,Except.bind,pure,Except.pure]

/-- Одно действие признано ненаступившим, но лишь второе доказательство
охватывает весь срок. До его доступности наступление условия по этим данным не установлено. -/
example :
    let action : Trigger := ⟨some 11,some ⟨20,none⟩⟩
    let proof : AbsenceFinding := ⟨23,15,by decide⟩
    (omissionAt 15 action [proof] 19).status 19 = .failed ∧
    (omissionAt 15 action [proof] 20).status 20 = .evidenceMissing ∧
    (omissionAt 15 action [proof] 23).status 23 = .met 15 :=
  ⟨rfl,rfl,rfl⟩

theorem conditional_compatible : Compatible model :=
  joint_implies_compatible _ conditional_realizable

structure ConcertHistory (P : Type) where
  agreement : Concert P
  paidFee : Nat
  paidBonus : Nat
  liked : Bool

inductive ConcertFinding (P : Type) where
  | collectible (duty : Option (Obligation P Nat))
  | supportedBonus (amount : Nat)

structure ConcertOutcome (P : Type) where
  organizer : P
  musician : P
  feeBalance : Nat
  justifiedBonus : Nat

def concertModel : Model (ConcertHistory P) Unit Unit Unit (ConcertFinding P) (ConcertOutcome P) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let h := a.history
    o.organizer = h.agreement.organizer ∧ o.musician = h.agreement.musician ∧
    o.feeBalance + min h.paidFee h.agreement.fee = h.agreement.fee ∧
    o.justifiedBonus ≤ h.paidBonus ∧ o.justifiedBonus ≤ h.agreement.bonus ∧
    (h.liked = false → o.justifiedBonus = 0) ∧
    (h.liked = true → (o.justifiedBonus = h.paidBonus ∨ o.justifiedBonus = h.agreement.bonus))
  derives a _ _ f := match f with
    | .collectible d => d = a.history.agreement.compellable a.history.paidFee
    | .supportedBonus b => b = a.history.agreement.bonusWithBasis a.history.liked a.history.paidBonus
  satisfies o _ f := match f with
    | .collectible d => d = Money.paymentDuty o.organizer o.musician id o.feeBalance
    | .supportedBonus b => b = o.justifiedBonus
  gap _ _ := False

theorem concert_realizable : JointlyRealizable (concertModel (P := P)) := by
  intro a _
  let h := a.history
  refine ⟨⟨h.agreement.organizer,h.agreement.musician,h.agreement.fee - h.paidFee,
    h.agreement.bonusWithBasis h.liked h.paidBonus⟩,⟨rfl,rfl,?_,?_⟩,?_⟩
  · dsimp [h]; omega
  · cases liked : a.history.liked <;> simp [h,Concert.bonusWithBasis,liked] <;> omega
  · intro _ _ f proof; cases f <;> exact proof

theorem concert_compatible : Compatible (concertModel (P := P)) :=
  joint_implies_compatible _ concert_realizable

end Obligations.Audit.ConditionalConsistency
