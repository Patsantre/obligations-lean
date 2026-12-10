import Obligations.ChoiceTiming
import Obligations.InterestForUse

/-! Последствия выбора и невозможности одного из двух исполнений.
Пункты 43 и 46 постановления Пленума ВС РФ № 54. -/

namespace Obligations.ChoiceConsequences
open ChoiceOfPerformance ChoiceTiming InterestForUse

/-- Для заёмного варианта установлены факт выдачи, применимая договорная
годовая ставка и остаток основной суммы за каждый день пользования. -/
structure LoanTerms (Act : Type) where
  repayment : Content Act
  fundedOn : Nat
  principalOn : Nat → Nat
  annualBps : Nat → Nat
  year : Nat → Year

def loanInterest [DecidableEq Act] (d : Determined Party Act) (loan : LoanTerms Act)
    (asOf : Nat) : Except InterestForUse.Issue (Option CurrencyClause.Nominal) := do
  if asOf < d.selectedOn ∨ d.duty.content ≠ loan.repayment then return none
  let start := max d.formedOn loan.fundedOn
  if asOf ≤ start then return some 0
  let amount ← accrueDays start asOf fun day =>
    .ok (dailyAmount (loan.principalOn day) (loan.annualBps day) (loan.year day))
  return some amount

inductive Responsibility where
  | neither | debtor | creditor

inductive Consequence where
  | remainingPerformance | remainingOrLosses | released
  deriving DecidableEq

/-- Одно из двух исполнений объективно невозможно до выбора. Указывается
лицо, которому право выбора принадлежало в этот момент. Нужна отдельная
квалификация при вине стороны, когда выбор принадлежит третьему лицу. -/
def beforeChoice (who : Holder) (cause : Responsibility) : Option Consequence :=
  match cause, who with
  | .neither, _ | .debtor, .debtor | .creditor, .creditor => some .remainingPerformance
  | .debtor, .creditor => some .remainingOrLosses
  | .creditor, .debtor => some .released
  | _, .thirdParty => none

inductive LossAssessment where
  | beforeFormation
  | selectedPerformanceLost
  | selectedPerformanceUnaffected
  | beforeElection (result : Option Consequence)
  deriving DecidableEq

/-- У одной из двух предусмотренных альтернатив утрачена возможность
исполнения. События в день утраты включены только при установленном
старшинстве выбора. Для более раннего выбора действует режим уже
определённого предмета. -/
def assessLoss [DecidableEq P] (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
    (limit : Deadline a.holder) (cal : PerformanceTerm.Calendar) (formed lossDay : Nat)
    (earlierEvents : List (Event P)) (lost other : P) (_different : lost ≠ other)
    (_exactlyTwo : ∀ p, a.available p ↔ p = lost ∨ p = other) (cause : Responsibility) : LossAssessment :=
  if lossDay < formed then .beforeFormation
  else match electionAsOf a limit cal formed lossDay earlierEvents with
    | some selection =>
      if selection.selected = lost then .selectedPerformanceLost else .selectedPerformanceUnaffected
    | none => .beforeElection (beforeChoice (limit.holderOn cal lossDay) cause)

inductive Remedy where
  | survivingPerformance | damagesForLostPerformance

/-- При выборе убытков положительная сумма доказана и прочие основания
ответственности установлены. Решение кредитора задаётся один раз. -/
def demand (result : Consequence) (debtor creditor : Party) (remaining : Content Act)
    (remedy : Remedy) (loss : Option Nat) (pay : Nat → Act) : Option (Obligation Party Act) :=
  match result, remedy with
  | .remainingPerformance, .survivingPerformance | .remainingOrLosses, .survivingPerformance =>
    some ⟨debtor, creditor, remaining⟩
  | .remainingOrLosses, .damagesForLostPerformance => do
    let amount ← loss
    Money.paymentDuty debtor creditor pay amount
  | _, _ => none

end Obligations.ChoiceConsequences
