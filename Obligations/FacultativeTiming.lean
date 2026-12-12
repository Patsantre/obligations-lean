import Obligations.ChoiceTiming

/-! Сарбаш, § 17 главы 2, с. 87–89; ст. 308.2, 320.1 ГК РФ.
Квалификация двух названных в договоре действий и осуществление замены.
Применяются также пп. 42, 47–48 постановления Пленума ВС РФ № 54. -/

namespace Obligations.FacultativeTiming
open ChoiceOfPerformance ChoiceTiming PerformanceTerm

inductive ContractReading where
  | severalPerformances
  | principalWithSubstitute
  | onePerformanceWithRemedies

/-- Рассматривается случай, когда ни к одному действию не приступили,
первоначальное право выбора в альтернативе у должника. Отдельно установлены
срок выбора и срок исполнения. Запрашивается исполнение после просрочки. -/
def MayDemandAfterInaction (f : Facultative (Content Act)) (reading : ContractReading)
    (choiceLimit : Deadline .debtor) (performanceTerm : Term) (cal : Calendar) (day : Nat)
    (requested : Content Act) : Prop :=
  (∃ w, performanceTerm.schedule cal day = .determined w ∧ w.last < day) ∧
    match reading with
    | .severalPerformances =>
      choiceLimit.phase cal day = .successor ∧
      Fixes (asTwoAlternatives f) .deadlineMissed .creditorDemands (.fixed requested)
    | .principalWithSubstitute => DemandUnder320_1 f .nothingBegunAtDeadline requested
    | .onePerformanceWithRemedies => requested = f.main

structure SubstituteTender (P : Type) where
  offered : P
  offeredOn : Nat
  creditedOn : Option Nat
  creditAfterOffer : ∀ d, creditedOn = some d → offeredOn ≤ d

private def dischargedBy (main : PerformanceHistory) (day : Nat) : Bool :=
  match main with
  | .pending => false
  | .fulfilled e => e.day ≤ day

/-- offered — надлежащее по прочим признакам предоставление. Дата соглашения
может быть позднее заключения договора. Стороны вправе ограничить право
замены при просрочке. Аргумент due — последний день срока основного исполнения. -/
def mayTender [DecidableEq P] (f : Facultative P) (agreementOn due : Nat)
    (allowedWhileLate : Bool) (main : PerformanceHistory) (t : SubstituteTender P) : Bool :=
  t.offered = f.substitute && agreementOn ≤ t.offeredOn && !dischargedBy main t.offeredOn &&
    (t.offeredOn ≤ due || allowedWhileLate)

def MustTakeAt [DecidableEq P] (f : Facultative P) (agreementOn due : Nat)
    (allowedWhileLate : Bool) (main : PerformanceHistory) (t : SubstituteTender P) (asOf : Nat) : Prop :=
  t.offeredOn ≤ asOf ∧ mayTender f agreementOn due allowedWhileLate main t = true ∧
  MustAcceptAsSubstitute f .properSubstituteTenderedByDebtor t.offered

/-- Одно предложение замены не прекращает требование. При установленном
полном исполнении надлежащей замены погашается исходная основная обязанность. -/
def datedMain [DecidableEq Act] (debtor creditor : Party) (f : Facultative (Content Act))
    (agreementOn due : Nat) (allowedWhileLate : Bool) (main : PerformanceHistory)
    (t : SubstituteTender (Content Act)) : DatedDuty Party Act :=
  let history := match t.creditedOn with
    | some d =>
      if mayTender f agreementOn due allowedWhileLate main t && !dischargedBy main d
      then .fulfilled ⟨d, true⟩ else main
    | none => main
  ⟨⟨debtor, creditor, f.main⟩, due, history⟩

theorem mustTakeAt_iff [DecidableEq P] (f : Facultative P) (agreementOn due : Nat)
    (late : Bool) (main : PerformanceHistory) (t : SubstituteTender P) (day : Nat) :
    MustTakeAt f agreementOn due late main t day ↔
      t.offeredOn ≤ day ∧ mayTender f agreementOn due late main t = true := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · rintro ⟨time,ok⟩
    refine ⟨time,ok,rfl,?_⟩
    simp [mayTender] at ok
    exact ok.1.1.1

/-- Последний день расчёта при зачтённой замене. История исполнения
самого основного предоставления учитывается отдельно. -/
def substituteCut [DecidableEq P] (f : Facultative P) (agreementOn due : Nat)
    (late : Bool) (main : PerformanceHistory) (t : SubstituteTender P) (day : Nat) :=
  match t.creditedOn with
  | none => day
  | some d => if mayTender f agreementOn due late main t then min day d else day

theorem substitute_periods [DecidableEq Act] (debtor creditor : Party) (f : Facultative (Content Act))
    (agreementOn due : Nat) (late : Bool) (main : PerformanceHistory)
    (t : SubstituteTender (Content Act)) (start day : Nat) :
    (datedMain debtor creditor f agreementOn due late main t).history.missedPeriods start day =
      main.missedPeriods start (substituteCut f agreementOn due late main t day) := by
  cases credit : t.creditedOn with
  | none => simp [datedMain,credit,substituteCut]
  | some d =>
    cases main with
    | pending =>
      cases ok : mayTender f agreementOn due late .pending t <;>
        simp [datedMain,substituteCut,credit,ok,dischargedBy,PerformanceHistory.missedPeriods]
    | fulfilled e =>
      cases ok : mayTender f agreementOn due late (.fulfilled e) t <;>
        simp [datedMain,substituteCut,credit,ok,dischargedBy,PerformanceHistory.missedPeriods]
      by_cases first : d < e.day <;> simp [first] <;> omega

theorem substitute_outstanding [DecidableEq Act] (debtor creditor : Party) (f : Facultative (Content Act))
    (agreementOn due : Nat) (late : Bool) (main : PerformanceHistory)
    (t : SubstituteTender (Content Act)) (day : Nat) :
    (datedMain debtor creditor f agreementOn due late main t).DueAndOutstanding day ↔
      (DatedDuty.mk ⟨debtor,creditor,f.main⟩ due main).DueAndOutstanding day ∧
      ¬ (MustTakeAt f agreementOn due late main t day ∧ ∃ d, t.creditedOn = some d ∧ d ≤ day) := by
  rw [mustTakeAt_iff]
  cases credit : t.creditedOn with
  | none => simp [datedMain,credit,DatedDuty.DueAndOutstanding]
  | some d =>
    have offered := t.creditAfterOffer d credit
    cases main with
    | pending =>
      cases ok : mayTender f agreementOn due late .pending t <;>
        simp [datedMain,credit,ok,dischargedBy,DatedDuty.DueAndOutstanding] <;> omega
    | fulfilled e =>
      cases ok : mayTender f agreementOn due late (.fulfilled e) t <;>
        simp [datedMain,credit,ok,dischargedBy,DatedDuty.DueAndOutstanding]
      by_cases first : d < e.day <;> simp [first] <;> omega

theorem cannotCompelSubstitute (f : Facultative (Content Act)) (deadline : Deadline .debtor)
    (term : Term) (cal : Calendar) (day : Nat) :
    ¬ MayDemandAfterInaction f .principalWithSubstitute deadline term cal day f.substitute := by
  intro claim
  exact f.distinct claim.2.2.symm

end Obligations.FacultativeTiming
