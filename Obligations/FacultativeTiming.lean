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

theorem cannotCompelSubstitute (f : Facultative (Content Act)) (deadline : Deadline .debtor)
    (term : Term) (cal : Calendar) (day : Nat) :
    ¬ MayDemandAfterInaction f .principalWithSubstitute deadline term cal day f.substitute := by
  intro claim
  exact f.distinct claim.2.2.symm

end Obligations.FacultativeTiming
