import Obligations.SuretyExtinction

/-! Сарбаш, гл. 3, § 11, с. 156–158. Две разные обязанности сообщить
сведения: о возражениях против требования и о состоявшемся платеже. -/
namespace Obligations.Surety
open UnilateralExercise Security RecipientPayment
variable {Id Party : Type}

private def knownBetween (event : Delivery) (first last : Nat) : Bool :=
  event.day.any fun d => first ≤ d && d ≤ last

inductive CourtResponse where
  | noProceedings | omitted | raised
  deriving DecidableEq

inductive ObjectionStatus where
  | preserved | cannotRaiseAgainstSurety | priorRulingControls
  deriving DecidableEq

/-- Одна конкретная претензия и одно возражение по основному долгу.
lastOpportunity — фактически установленный последний момент, когда
сведения ещё можно было использовать против кредитора. -/
structure ObjectionNotice where
  demandOn : Nat
  lastOpportunity : Nat
  ordered : demandOn ≤ lastOpportunity
  noticeToDebtor : Delivery := .undelivered
  joinedToCase : Delivery := .undelivered
  objectionKnownFrom : Nat
  reportedToSurety : Delivery := .undelivered
  evidenceAvailableOn : Option Nat := none
  evidenceSent : Delivery := .undelivered
  response : CourtResponse := .noProceedings
  retainedByAgreement : Bool := false
  /-- Вступившее в силу решение обязательно для участников именно по данному вопросу. -/
  bindingRulingOnIssue : Bool := false

def ObjectionNotice.debtorInformed (n : ObjectionNotice) (day : Nat) : Bool :=
  knownBetween n.noticeToDebtor n.demandOn day || knownBetween n.joinedToCase n.demandOn day

/-- Что извещённый должник ещё должен сообщить на выбранный день.
Сообщение самого возражения и передача уже имеющихся доказательств —
самостоятельные факты. -/
structure Disclosure where
  reportObjection : Bool
  provideEvidence : Bool
  deriving DecidableEq

def ObjectionNotice.outstanding (n : ObjectionNotice) (day : Nat) : Disclosure :=
  let duty := n.debtorInformed day && n.objectionKnownFrom ≤ day
  let first := max n.demandOn n.objectionKnownFrom
  let evidenceDue := n.evidenceAvailableOn.any fun fromDay =>
    fromDay ≤ day && !knownBetween n.evidenceSent (max first fromDay) day
  ⟨duty && !knownBetween n.reportedToSurety first day, duty && evidenceDue⟩

def ObjectionNotice.status (n : ObjectionNotice) : ObjectionStatus :=
  if n.bindingRulingOnIssue then .priorRulingControls
  else if n.retainedByAgreement || !n.debtorInformed n.lastOpportunity ||
      n.lastOpportunity < n.objectionKnownFrom then .preserved
  else
    let missing := n.outstanding n.lastOpportunity
    if !missing.reportObjection && n.response = .omitted then .preserved
    else if missing.reportObjection || missing.provideEvidence then .cannotRaiseAgainstSurety
    else .preserved

inductive NoticeIssue where
  | terms (reason : Issue) | differentDebt | contestedTimeline | earlierDecisionRequired
  | debtorPaymentExceedsBalance | outsideOriginalDemand | overlappingPriceGrounds
  | principalAllocation (reason : EndIssue)
  deriving DecidableEq

inductive BorrowerDefence where
  | expiredLimitation
  /-- Объём правомерного приостановления по той же продаже на дату
  первоначального спора; его можно получить из saleDispute. -/
  | suspendedPrice (protectedAmount : Nat)

structure DisclosedDefence where
  ground : BorrowerDefence
  communication : ObjectionNotice

/-- Один ранее предъявленный спорный основной долг. Выплата поручителя
последовала после спора. Все внутренние возвраты относятся к этой части
капитала. Возражения проверяются по отдельности. При нескольких оценках
недопоставки нужен совокупный объём без пересечений. -/
def transferredClaim [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (disputed : Debt Id Party) (reviewDay asOf : Nat) (entries : List DisclosedDefence) :
    Except NoticeIssue (Option (Obligation Party Nat)) := do
  let t := f.terms
  if !t.selects disputed.id disputed.debtor disputed.creditor || disputed.id != f.loan.id ||
      disputed.debtor != f.loan.debtor || disputed.creditor != f.loan.creditor then
    throw .differentDebt
  if asOf ≤ reviewDay then throw .contestedTimeline
  let principalReceipt := fun (r : Receipt Id) => r.under = some t.id && r.debt = disputed.id && r.part = .principal
  if received f.journal reviewDay principalReceipt > 0 then throw .contestedTimeline
  let paid := received f.journal asOf principalReceipt
  if paid = 0 then return none
  let mut expired := Limitation.notExpired
  let mut suspended := none
  for entry in entries do
    let n := entry.communication
    if n.lastOpportunity != reviewDay then throw .contestedTimeline
    if n.objectionKnownFrom ≤ asOf then
      match n.status with
      | .priorRulingControls => throw .earlierDecisionRequired
      | .cannotRaiseAgainstSurety => pure ()
      | .preserved =>
        match entry.ground with
        | .expiredLimitation => expired := .expiryPleadedBySurety
        | .suspendedPrice amount =>
          if suspended.isSome then throw .overlappingPriceGrounds
          suspended := some amount
  let merits : Hearing Id Party := {
    secured := disputed.id
    underlyingLimitation := expired
    suspendedPrice := suspended.getD 0}
  let principalOnly := {t with covers := fun (c : Component) => c == Component.principal && t.covers c}
  let assessed := fun hearing => (principalOnly.amount reviewDay [disputed] f.journal none hearing).mapError
    NoticeIssue.terms
  let gross ← assessed none
  if paid > gross then throw .outsideOriginalDemand
  let available := min paid (← assessed (some merits))
  return Money.paymentDuty disputed.debtor t.surety id (available - totalBy f.returnedToSurety asOf)

structure ConsecutivePayments (Id Party : Type) where
  opening : RecoveryFile Id Party
  debtorPayment : AmountOnDay
  suretyPayment : AmountOnDay
  /-- При одной дате порядок внутри дня установлен: должник уплатил первым. -/
  debtorFirst : debtorPayment.day ≤ suretyPayment.day
  demand : DemandFacts := {}
  imputation : Imputation := .unsecuredFirst

structure PaymentSplit where
  creditedFromSurety : Nat
  excess : Nat
  repeated : Nat
  deriving DecidableEq

def splitPayment (cash withoutFirst afterFirst : Nat) : PaymentSplit :=
  let credited := min cash afterFirst
  ⟨credited, cash - credited, min cash withoutFirst - credited⟩

theorem cashAccounted (cash withoutFirst afterFirst : Nat) :
    let s := splitPayment cash withoutFirst afterFirst
    s.creditedFromSurety + s.excess = cash ∧ s.repeated ≤ s.excess := by
  simp only [splitPayment]
  omega

structure PostedPayments (Id Party : Type) extends PaymentSplit where
  file : RecoveryFile Id Party

/-- Для текущего займа у кредитора одна просроченная сумма капитала.
Остаток перед вторым платежом и расчёт без первого платежа сделаны по
тем же условиям поручительства на ту же дату. Тем самым видна сумма,
которая повторяет надлежащее исполнение должника, в том числе при лимите.
Оба поступления уже состоялись; в opening они ещё не записаны. Второе
поступление предназначено именно для обязанности поручителя. Возможное
исполнение за должника по другому основанию устанавливается отдельно. -/
def ConsecutivePayments.post [DecidableEq Id] [DecidableEq Party] (p : ConsecutivePayments Id Party) :
    Except NoticeIssue (PostedPayments Id Party) := do
  let f := p.opening
  let a := f.loan
  if !f.terms.selects a.id a.debtor a.creditor then throw .differentDebt
  let before := loanPosition (postedInstallments a f.journal) f.status f.calendar p.debtorPayment.day
  if before.due < p.debtorPayment.amount then throw .debtorPaymentExceedsBalance
  let day := p.suretyPayment.day
  let byDebtor : Receipt Id := ⟨a.id,p.debtorPayment.day,.principal,p.debtorPayment.amount,none⟩
  let first := f.journal ++ [byDebtor]
  let dueWith := fun journal =>
    (({f with journal := journal} : RecoveryFile Id Party).collectiblePrincipal day p.demand none p.imputation).mapError
      NoticeIssue.principalAllocation
  let withoutFirst ← dueWith f.journal
  let afterFirst ← dueWith first
  let split := splitPayment p.suretyPayment.amount withoutFirst afterFirst
  let bySurety : Receipt Id := ⟨a.id,day,.principal,split.creditedFromSurety,some f.terms.id⟩
  return ⟨split, {f with journal := first ++ [bySurety]}⟩

inductive PaymentAwareness where
  | suretyUnknownToDebtor | informedBeforePaying | knewIndependently | uninformed
  deriving DecidableEq

/-- Уведомление именно об этом платеже. Своевременность устанавливается
по обстоятельствам; один календарный день может включать обе передачи.
Поле beforeOnSameDay определяет их установленный порядок. -/
structure PaymentNotice where
  suretyKnownToDebtor : Bool
  delivery : Delivery := .undelivered
  beforeOnSameDay : Bool := false
  suretyAlreadyKnew : Bool := false

def PaymentNotice.awareness (n : PaymentNotice) (debtorDay suretyDay : Nat) : PaymentAwareness :=
  if !n.suretyKnownToDebtor then .suretyUnknownToDebtor
  else if n.delivery.day.any (fun d => debtorDay ≤ d && (d < suretyDay || (d = suretyDay && n.beforeOnSameDay)))
    then .informedBeforePaying
  else if n.suretyAlreadyKnew then .knewIndependently else .uninformed

inductive PaymentMessage (Id : Type) where
  | notifyImmediately (debt : Id) (amount : Nat)
  deriving DecidableEq

/-- Обязанность сообщить о надлежащем платеже возникает сразу. Оценка
своевременности уже доставленного сообщения не сводится к числу дней.
Состояние на конец дня; порядок относительно второго платежа в тот же
день проверяет awareness. -/
def PaymentNotice.duty (n : PaymentNotice) (debtor surety : Party) (debt : Id)
    (payment : AmountOnDay) (asOf : Nat) : Option (Obligation Party (PaymentMessage Id)) :=
  if payment.amount = 0 || asOf < payment.day || !n.suretyKnownToDebtor ||
      knownBetween n.delivery payment.day asOf then none
  else some ⟨debtor,surety,.perform (.notifyImmediately debt payment.amount)⟩

end Obligations.Surety
