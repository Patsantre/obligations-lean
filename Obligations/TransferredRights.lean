import Obligations.ClaimTransferPayment
import Obligations.ConditionalPerformance
import Obligations.ChoiceSettlement
import Obligations.SuretySubrogation

namespace Obligations.ClaimTransfer
open Surety (Moment)
variable {Key Party Item Act : Type}

inductive Component where
  | loanInterest | defaultInterest | penalty | security | independentGuarantee | other
  deriving DecidableEq

inductive Attribution where
  | undetermined | uniformRate | established (newPart : Nat)
  deriving DecidableEq

inductive DistributionTerm where | followsPrincipal | stays | specified (part : Portion)
  deriving DecidableEq

structure RelatedRight (Key Party : Type) where
  id : Key
  principal : Key
  principalDebtor : Party
  creditor : Party
  obligor : Party
  kind : Component
  /-- Принадлежность и размер определены на момент перехода. Размер
  начисленного требования указывается за вычетом уже полученного. -/
  valuedAt : Moment
  units : Nat
  attribution : Attribution := .undetermined
  agreement : DistributionTerm := .followsPrincipal
  /-- При наличии специального правила закона оно имеет приоритет. -/
  statute : Option DistributionTerm := none

structure Shares where
  original : Nat
  assignee : Nat
  deriving DecidableEq

def Shares.ofPart (total part : Nat) : Shares := ⟨total-part,min total part⟩

theorem Shares.accountsForAll (total part : Nat) :
    (Shares.ofPart total part).original + (Shares.ofPart total part).assignee = total := by
  simp [Shares.ofPart]

inductive RightIssue where
  | account (why : Issue) | identity | valuationDate | attribution | exceedsRight | sharedSecurity
  | surety (why : Surety.Issue)
  | interest (why : InterestForUse.Issue) | period
  | independentGuarantee
  deriving DecidableEq

/-- Раздельная денежная или натуральная величина связанного права. Для
общего лимита обеспечения применяется отдельный расчёт SharedCover. -/
def File.relatedShares [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (r : RelatedRight Key Party) : Except RightIssue Shares := do
  let m := f.proposal.move
  if r.principal != f.claim.id || r.principalDebtor != f.claim.debtor || r.creditor != f.claim.creditor then throw .identity
  if r.valuedAt != m.effective then throw .valuationDate
  if r.kind = .independentGuarantee then throw .independentGuarantee
  let s ← f.onTransfer |>.mapError RightIssue.account
  if !s.finding.passes then return ⟨r.units,0⟩
  let part ← match r.statute.getD r.agreement with
    | .stays => pure 0
    | .specified n => (n.resolve r.units).mapError RightIssue.account
    | .followsPrincipal => do
      if s.retained = 0 then pure r.units
      else if r.units = 0 then pure 0
      else match r.attribution with
        | .undetermined => throw (if r.kind = .security then .sharedSecurity else .attribution)
        | .established n => if n > r.units then throw .exceedsRight else pure n
        | .uniformRate =>
          if r.kind = .security then throw .sharedSecurity
          ((Portion.fraction (s.holderBalance+s.byIdentity) (s.remaining+s.byIdentity)).resolve r.units).mapError RightIssue.account
  return Shares.ofPart r.units part

def Shares.duties [DecidableEq Party] (s : Shares) (r : RelatedRight Key Party) (recipient : Party) (perform : Nat → Act) :=
  (Money.paymentDuty r.obligor r.creditor perform s.original, if r.obligor == recipient then none else Money.paymentDuty r.obligor recipient perform s.assignee)

inductive FutureInterest where | followsPrincipal | reserved | allToAssignee deriving DecidableEq

/-- Проценты за последующие дни на фактические непогашенные доли. По
условию договора база фиксируется на указанную отметку каждого дня.
Начисленное до границы учитывается отдельно через relatedShares.
Дроби сохраняются до согласованного округления за период. -/
def File.interestAfter [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (fromExclusive through fixing : Nat) (ownership : FutureInterest)
    (regime : InterestForUse.Regime) (calendar : Nat → InterestForUse.Day) :
    Except RightIssue (CurrencyClause.Nominal × CurrencyClause.Nominal) := do
  if !f.claim.monetary then throw .identity
  if fromExclusive < f.proposal.move.effective.day || through < fromExclusive then throw .period
  if f.completeThrough.before ⟨through,fixing⟩ then throw (.account .incompleteHistory)
  let mut oldInterest : CurrencyClause.Nominal := 0
  let mut newInterest : CurrencyClause.Nominal := 0
  for day in [fromExclusive+1:through+1] do
    let s ← (f.atTime ⟨day,fixing⟩).mapError RightIssue.account
    let newBase := if !s.finding.passes then 0 else match ownership with
      | .followsPrincipal => s.holderBalance | .reserved => 0 | .allToAssignee => s.remaining
    if s.remaining > 0 then
      let terms := calendar day
      let rate ← (regime.rate terms).mapError RightIssue.interest
      oldInterest := InterestForUse.add oldInterest (InterestForUse.dailyAmount (s.remaining-newBase) rate terms.year)
      newInterest := InterestForUse.add newInterest (InterestForUse.dailyAmount newBase rate terms.year)
  return (oldInterest,newInterest)

/-- Поручительство покрывает обе части одного основного долга. Кумулятивный
предел и все доступные возражения первоначально оценены по общим правилам
поручительства. После выплаты на конкретную часть уменьшаются и её остаток,
и доступный общий предел ответственности. -/
structure SharedCover where
  underlying : Shares
  available : Nat
  deriving DecidableEq

inductive Side where | original | assignee deriving DecidableEq

def SharedCover.callable (c : SharedCover) (who : Side) :=
  min c.available (match who with | .original => c.underlying.original | .assignee => c.underlying.assignee)

def SharedCover.pay (c : SharedCover) (who : Side) (received : Nat) : SharedCover :=
  let used := min received (c.callable who)
  let left := match who with
    | .original => {c.underlying with original := c.underlying.original-used}
    | .assignee => {c.underlying with assignee := c.underlying.assignee-used}
  ⟨left,c.available-used⟩

theorem SharedCover.singleLimit (c : SharedCover) (who : Side) (received : Nat) :
    (c.pay who received).available + min received (c.callable who) = c.available := by
  have bound : c.callable who ≤ c.available := Nat.min_le_left _ _
  simp only [pay]
  omega

/-- Поручительство по конкретному долгу полностью охватывает основной долг
до общего лимита. Переданная выписка и журнал поручителя полны на дату.
Начисления, не входящие в основной долг, должны оцениваться отдельно. -/
def File.principalCover [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (cut : Moment) (terms : Surety.Terms Key Party)
    (debt : Surety.Debt Key Party) (journal : List (Surety.Receipt Key))
    (loss : Option (Key × Surety.Impairment) := none) (hearing : Option (Surety.Hearing Key Party) := none)
    (dueForAssignee : Option Nat := none) : Except RightIssue SharedCover := do
  if !f.claim.monetary || debt.id != f.claim.id || debt.debtor != f.claim.debtor ||
      debt.creditor != f.claim.creditor || !terms.selects debt.id debt.debtor debt.creditor then throw .identity
  let s ← (f.atTime cut).mapError RightIssue.account
  let principalOnly := {debt with charges := {}}
  let cap ← (terms.amount cut.day [principalOnly] journal loss hearing).mapError RightIssue.surety
  let parts := if s.finding.passes then Shares.mk s.retained s.holderBalance else ⟨s.remaining,0⟩
  let due := min debt.overduePrincipal s.remaining
  let assigned ← match dueForAssignee with
    | some n => pure n
    | none => if parts.original = 0 then pure due else if parts.assignee = 0 || due = 0 then pure 0
              else if due = s.remaining then pure parts.assignee else throw .attribution
  if assigned > min parts.assignee due || due-assigned > parts.original then throw .exceedsRight
  if s.finding.passes && f.proposal.move.toParty = terms.surety then
    return ⟨⟨due-assigned,0⟩,min cap (due-assigned)⟩
  return ⟨⟨due-assigned,assigned⟩,min cap due⟩

/-- Законный переход к поручителю. Исходная выписка по ст. 365 уже различает
оплаченный поручителем долг и последующие возмещения ему. -/
def sharesAfterSurety [DecidableEq Key] [DecidableEq Party] (f : Surety.RecoveryFile Key Party) (day : Nat) :
    Except Surety.RecoveryIssue Shares := do
  let b ← f.balances day
  return ⟨b.originalCreditor,b.surety⟩

structure ExerciseTerms where
  maturity : PerformanceTerm.Term
  calendar : PerformanceTerm.Calendar := {}
  condition : Option ConditionalPerformance.Condition := none
  /-- Даты определены по исходному требованию с учётом применимых оснований
  перерыва или приостановления давности. Вторая дата — надлежащее заявление. -/
  firstDayTimeBarred : Option Nat := none
  pleadedOn : Option Nat := none

inductive Enforceability where | notDue | conditionFailed | evidenceMissing | timeBarred | enforceable
  deriving DecidableEq

def ExerciseTerms.onDay (terms : ExerciseTerms) (day : Nat) : Enforceability := Id.run do
  if let some condition := terms.condition then
    match condition.status day with
    | .failed => return .conditionFailed
    | .evidenceMissing => return .evidenceMissing
    | .waiting => return .notDue
    | .met _ => pure ()
  let .determined window := terms.maturity.schedule terms.calendar day | return .notDue
  if day < window.last then return .notDue
  if terms.firstDayTimeBarred.any (· ≤ day) && terms.pleadedOn.any (· ≤ day) then return .timeBarred
  return .enforceable

/-- На конец дня проверяем возможность взыскать обе доли по исходным сроку,
условию и заявлению о давности. Наличие самого права учитывается в File.atTime. -/
def File.enforceableClaims [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (terms : ExerciseTerms) (cut : Moment) (perform : Item → Nat → Act) :
    Except Issue (Enforceability × Option (Obligation Party Act) × Option (Obligation Party Act)) := do
  let s ← f.atTime cut
  let status := terms.onDay cut.day
  let claims := if status != Enforceability.enforceable then (none,none)
                else if s.finding.passes then (s.retainedClaim f.claim perform,s.claim f.claim perform)
                else (s.claim f.claim perform,none)
  return (status,claims)

/-- При замене кредитора в полном альтернативном требовании сохраняются
и набор вариантов, и управомоченный на выбор. -/
def File.alternativeAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (id : Key) (d : ChoiceSettlement.AlternativeDuty Party Act) (cut : Moment) :
    Except RightIssue (Option (ChoiceSettlement.AlternativeDuty Party Act)) := do
  if id != f.claim.id || d.debtor != f.claim.debtor || d.creditor != f.claim.creditor then throw .identity
  let s ← (f.atTime cut).mapError RightIssue.account
  if s.splitAtTransfer then throw (.account .partialTitle)
  if s.remaining = 0 then return none
  return some {d with creditor := s.holder}

end Obligations.ClaimTransfer
