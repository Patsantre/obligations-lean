import Obligations.Surety
import Obligations.InterestForUse

/-! Глава 3, §§ 9–10. Расчёты после принятой выплаты по поручительству.
Имущественные права и сумма, которую сегодня можно взыскать, различаются. -/
namespace Obligations.Surety
open Security RecipientPayment
variable {Id Party : Type}

structure Balances where
  originalCreditor : Nat
  surety : Nat
  deriving DecidableEq

structure Distribution where
  toCreditor : Nat
  toSurety : Nat
  surplus : Nat
  remaining : Balances
  deriving DecidableEq

inductive Priority where
  | originalFirst
  /-- Установленное соглашение между кредитором и поручителем определило
  часть этой выручки, причитающуюся поручителю (п. 19 Пленума № 45). -/
  | agreed (toSurety : Nat)

inductive RecoveryIssue where
  | suretyTerms (reason : Issue) | differentDebt | invalidAllocation
  | rateOrPeriod (reason : InterestForUse.Issue) | roundingNeeded
  deriving DecidableEq

/-- Оба остатка обеспечены одним и тем же залогом. Выручка уже очищена
от расходов и требований третьих лиц с более высоким приоритетом. -/
def Balances.distribute (b : Balances) (proceeds : Nat) (priority := Priority.originalFirst) :
    Except RecoveryIssue Distribution := do
  let usable := min proceeds (b.originalCreditor + b.surety)
  let junior := match priority with
    | .originalFirst => usable - b.originalCreditor
    | .agreed amount => amount
  if junior > usable ∨ junior > b.surety ∨ usable - junior > b.originalCreditor then throw .invalidAllocation
  let senior := usable - junior
  return ⟨senior, junior, proceeds - usable, ⟨b.originalCreditor - senior, b.surety - junior⟩⟩

theorem distributionConserves (b : Balances) (proceeds : Nat) (p : Priority) (d : Distribution)
    (valid : b.distribute proceeds p = .ok d) :
    d.toCreditor + d.toSurety + d.surplus = proceeds ∧
    d.toCreditor + d.remaining.originalCreditor = b.originalCreditor ∧
    d.toSurety + d.remaining.surety = b.surety := by
  unfold Balances.distribute at valid
  dsimp at valid
  split at valid
  · contradiction
  · cases valid
    simp only
    omega

theorem originalPriority (b : Balances) (proceeds : Nat) (d : Distribution)
    (valid : b.distribute proceeds = .ok d) :
    d.toSurety = (Collateral.mk proceeds b.originalCreditor).recoverable b.surety ∧
    (0 < d.toSurety → d.remaining.originalCreditor = 0) := by
  unfold Balances.distribute at valid
  dsimp at valid
  split at valid
  · contradiction
  · cases valid
    simp only [Collateral.recoverable]
    omega

structure RecoveryFile (Id Party : Type) where
  terms : Terms Id Party
  loan : Installments Id Party
  status : LoanStatus := .binding
  calendar : PerformanceTerm.Calendar := {}
  journal : List (Receipt Id) := []
  /-- Отдельный журнал по этому долгу перед этим поручителем. Здесь только
  суммы, отнесённые в погашение перешедшего основного требования. -/
  returnedToSurety : List AmountOnDay := []

def RecoveryFile.paid (f : RecoveryFile Id Party) [DecidableEq Id] (day : Nat) : Nat :=
  received f.journal day (fun r => r.debt = f.loan.id && r.under = some f.terms.id)

def RecoveryFile.unreimbursed (f : RecoveryFile Id Party) [DecidableEq Id] (day : Nat) : Nat :=
  f.paid day - totalBy f.returnedToSurety day

private def RecoveryFile.check [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party) :
    Except RecoveryIssue Unit := do
  f.terms.check |>.mapError RecoveryIssue.suretyTerms
  if !f.terms.selects f.loan.id f.loan.debtor f.loan.creditor then throw .differentDebt

/-- Исходный кредитор сохраняет также непросроченную часть капитала.
В charges вводятся все оставшиеся начисления по обеспеченному долгу
до вычета поступлений из journal. -/
def RecoveryFile.balances [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (day : Nat) (charges : Ancillary := {}) : Except RecoveryIssue Balances := do
  f.check
  let live := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day
  let debt : Debt Id Party := ⟨live.id, live.debtor, live.creditor, 0, charges, {}⟩
  let extras ← (debt.covered (· != .principal) day f.journal).mapError RecoveryIssue.suretyTerms
  return ⟨live.balance + extras, f.unreimbursed day⟩

inductive EvidenceAct (Id : Type) where
  | provideDocuments (debt : Id) (amount : Nat)
  | handOverSecurityRights (debt : Id) (amount : Nat)
  deriving DecidableEq

/-- Сначала происходит законный переход. Затем кредитор обязан передать
удостоверяющие документы и обеспечение. При частичной выплате речь идёт
о подтверждении соответствующей части. Способ оформления установлен сторонами. -/
def RecoveryFile.handover [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (day evidenceProvidedFor rightsHandedFor : Nat) (otherSecurityExists : Bool) := do
  f.check
  let paid := f.paid day
  let obligation := fun (make : Id → Nat → EvidenceAct Id) qty => Money.paymentDuty f.loan.creditor f.terms.surety (make f.loan.id) qty
  return (obligation EvidenceAct.provideDocuments (paid - evidenceProvidedFor),
    obligation EvidenceAct.handOverSecurityRights (if otherSecurityExists then paid - rightsHandedFor else 0))

/-- Выбор по п. 18 Пленума № 45. Сумма дополнительных начислений по
исходным условиям рассчитана только для перешедшей части и уже за вычетом
погашений. Для второго варианта календарь содержит ставку по ст. 395
и фактическую продолжительность года. -/
inductive RecoveryChoice where
  | originalTerms (netAdditional : Nat)
  | interestOnPayment (startsAfter : Nat)
      (calendar : Nat → InterestForUse.Year × Option Nat)
      (rounding : CurrencyClause.Rounding) (interestAlreadyReceived : Nat)

inductive InternalRule where
  | statutory
  | special (dueUnderApplicableRule : Nat)

def RecoveryFile.additional [DecidableEq Id] (f : RecoveryFile Id Party)
    (day : Nat) (choice : RecoveryChoice) : Except RecoveryIssue Nat := do
  match choice with
  | .originalTerms due => return due
  | .interestOnPayment fromDay calendar rounding receivedInterest =>
    if day ≤ fromDay then return 0
    let exact ← (InterestForUse.accrueDays fromDay day (fun d => do
      let base := f.unreimbursed (d-1)
      if base = 0 then return 0
      let (year, rate?) := calendar d
      let some rate := rate? | throw .rateMissing
      return InterestForUse.dailyAmount base rate year)).mapError RecoveryIssue.rateOrPeriod
    let .ok rounded := exact.quote .one rounding | throw .roundingNeeded
    return rounded - receivedInterest

/-- Один долг с общим сроком для возмещения уплаченной части. Для траншей
с разными сроками ведут отдельный расчёт. Иные доказанные убытки указаны
после вычета покрытого начислениями. Собственные санкции поручителя и
исполнительский сбор в принятые выплаты по основному долгу не входят. -/
def RecoveryFile.againstDebtor [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (day payableFrom : Nat) (choice : RecoveryChoice) (otherNetLoss := 0)
    (rule := InternalRule.statutory) : Except RecoveryIssue (Option (Obligation Party Nat)) := do
  f.check
  if f.paid day = 0 then return none
  let amount ← match rule with
    | .special due => pure due
    | .statutory => do
      if day < payableFrom then pure 0
      else
        let eligible := match choice with
          | .interestOnPayment start cal rounding interestPaid =>
            RecoveryChoice.interestOnPayment (max start payableFrom) cal rounding interestPaid
          | c => c
        let added ← f.additional day eligible
        pure (f.unreimbursed day + added + otherNetLoss)
  return Money.paymentDuty f.loan.debtor f.terms.surety (fun n => n) amount

/-- Расчёт по исходным условиям без дополнительных начислений и убытков. -/
theorem RecoveryFile.principalAgainstDebtor [DecidableEq Id] [DecidableEq Party]
    (f : RecoveryFile Id Party) (day payableFrom : Nat)
    (valid : f.terms.check = .ok ())
    (selected : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true) :
    f.againstDebtor day payableFrom (.originalTerms 0) =
      .ok (Money.paymentDuty f.loan.debtor f.terms.surety id
        (if payableFrom ≤ day then f.unreimbursed day else 0)) := by
  have check : f.check = .ok () := by
    simp [RecoveryFile.check,valid,selected,Except.mapError]
  by_cases paid : f.paid day = 0
  · simp [RecoveryFile.againstDebtor,check,paid,RecoveryFile.unreimbursed,Money.paymentDuty]
    rfl
  · by_cases due : payableFrom ≤ day
    · have h : ¬ day < payableFrom := by omega
      simp [RecoveryFile.againstDebtor,check,paid,h,due,RecoveryFile.additional]
      rfl
    · have h : day < payableFrom := by omega
      simp [RecoveryFile.againstDebtor,check,paid,h,due]
      rfl

/-- Один принявший наследство наследник, один сохранившийся денежный долг.
Лимит — стоимость перешедшего ему имущества при открытии наследства,
уменьшенная на уже использованную по долгам наследодателя часть. -/
structure Heir (Party : Type) where
  party : Party
  inheritedValue : Nat
  usedForEstateDebts : Nat := 0

def Heir.available (heir : Heir Party) (outstanding : Nat) :=
  min outstanding (heir.inheritedValue - heir.usedForEstateDebts)

def Heir.claim (heir : Heir Party) (creditor : Party) (outstanding : Nat) :=
  Money.paymentDuty heir.party creditor (fun n => n) (heir.available outstanding)

end Obligations.Surety
