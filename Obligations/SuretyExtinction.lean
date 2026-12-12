import Obligations.SuretySubrogation

/-! Глава 3, § 12, п. 1, с. 158–161. Сохранение поручительства при
частичном исполнении и при ликвидации должника. Денежный капитал займа,
без новых начислений после ликвидации. -/
namespace Obligations.Surety
open Security
variable {Id Party : Type}

structure PrincipalParts where
  secured : Nat
  unsecured : Nat
  deriving DecidableEq

structure AppliedPayment where
  toSecured : Nat
  toUnsecured : Nat
  surplus : Nat
  remaining : PrincipalParts
  deriving DecidableEq

inductive Imputation where | unsecuredFirst | securedFirstByAgreement deriving DecidableEq

def PrincipalParts.apply (p : PrincipalParts) (cash : Nat) (order := Imputation.unsecuredFirst) :
    AppliedPayment :=
  let toSecured := match order with
    | .unsecuredFirst => min p.secured (cash - p.unsecured)
    | .securedFirstByAgreement => min p.secured cash
  let toFree := min p.unsecured (cash - toSecured)
  ⟨toSecured, toFree, cash - toSecured - toFree, ⟨p.secured - toSecured, p.unsecured - toFree⟩⟩

theorem partialPaymentConserved (p : PrincipalParts) (cash : Nat) (order : Imputation) :
    let a := p.apply cash order
    a.toSecured + a.toUnsecured + a.surplus = cash ∧
    a.remaining.secured + a.toSecured = p.secured ∧
    a.remaining.unsecured + a.toUnsecured = p.unsecured := by
  cases order <;> simp only [PrincipalParts.apply] <;> omega

theorem uncoveredIsPaidFirst (p : PrincipalParts) (cash : Nat) :
    (p.apply cash).remaining.secured = min p.secured (p.secured + p.unsecured - cash) := by
  simp only [PrincipalParts.apply]
  omega

inductive EndIssue where
  | terms (reason : Issue) | debtMismatch | otherAllocationNeeded
  | allocation (reason : PaymentAllocation.Unresolved) | simultaneousEvents | filingScopeUnresolved
  | receiptMismatch
  deriving DecidableEq

/-- Лимит выплат за весь срок берётся из действующего поручительства;
на остаток капитала наложен именно его ещё свободный предел. Срез для
одного поименованного долга, без конкурирующих обеспеченных начислений. -/
def RecoveryFile.principalParts [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (day : Nat) (order := Imputation.unsecuredFirst) : Except EndIssue PrincipalParts := do
  let t := f.terms
  t.check |>.mapError EndIssue.terms
  if !t.selects f.loan.id f.loan.debtor f.loan.creditor then throw .debtMismatch
  match t.scope with
  | .specified _ => pure ()
  | _ => throw .otherAllocationNeeded
  let position := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day
  let paid := received f.journal day (fun r => r.under = some t.id)
  -- По особому соглашению сначала погашается обеспеченная часть. Платежи
  -- до выдачи поручительства учтены в капитале, но не расходуют новый лимит.
  -- Платежи должника в день выдачи здесь зачислены уже после выдачи.
  let fromDebtor := match order with
    | .unsecuredFirst => 0
    | .securedFirstByAgreement =>
      totalBy (f.loan.payments.filter (fun p => t.effectiveFrom ≤ p.day)) day +
        received f.journal day (fun r => r.debt = f.loan.id && r.part = .principal &&
          r.under.isNone && t.effectiveFrom ≤ r.day)
  let secured := if day < t.effectiveFrom || !t.activeOn day || !t.covers .principal then 0
    else t.totalPaymentLimit.elim position.balance (fun cap => min position.balance (cap - paid - fromDebtor))
  return ⟨secured,position.balance - secured⟩

def RecoveryFile.collectiblePrincipal [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (day : Nat) (demand : DemandFacts := {}) (hearing : Option (Hearing Id Party) := none)
    (order := Imputation.unsecuredFirst) : Except EndIssue Nat := do
  let debt := loanDebt f.loan f.status f.calendar day f.journal {} demand
  let available ← (f.terms.amount day [debt] f.journal none hearing).mapError EndIssue.terms
  match order with
  | .unsecuredFirst => return available
  | .securedFirstByAgreement => return min available (← f.principalParts day order).secured

/-- Два подлежащих исполнению однородных долга между теми же лицами,
поручительством обеспечен только первый. Своевременное назначение платежа
и очередность из главы 2 используются и для журнала поручительства. -/
def postAcrossLoans [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (other : Installments Id Party) (day cash : Nat) (direction : PaymentAllocation.Direction Id)
    (imputation := Imputation.unsecuredFirst) :
    Except EndIssue (List (Receipt Id)) := do
  if other.id = f.loan.id || other.debtor != f.loan.debtor || other.creditor != f.loan.creditor then
    throw .debtMismatch
  let parts ← f.principalParts day imputation
  if parts.secured = 0 then throw .otherAllocationNeeded
  let first := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day
  let second := (postedInstallments other f.journal).position day
  if first.balance != first.due || second.balance != second.due then throw .otherAllocationNeeded
  let order ← match direction with
    | .atPayment key | .promptlyAfter key =>
      if key = f.loan.id then pure (PaymentAllocation.Order.only .first)
      else if key = other.id then pure (.only .second)
      else throw (.allocation .unknownContract)
    | .late | .absent => pure (.firstThen .second)
  let shares ← (order.allocate ⟨first.due,second.due⟩ cash).mapError EndIssue.allocation
  return f.journal ++ [⟨f.loan.id,day,.principal,shares.val.first,none⟩,
    ⟨other.id,day,.principal,shares.val.second,none⟩]

structure Moment where
  day : Nat
  withinDay : Nat
  deriving DecidableEq

def Moment.before (m n : Moment) : Bool :=
  m.day < n.day || (m.day = n.day && m.withinDay < n.withinDay)

inductive FilingRoute where
  | court | suretyInsolvencyRegister | suretyLiquidationCommission
  | mandatoryPretrialClaim | informalDemand
  deriving DecidableEq

/-- Надлежащим образом предъявленное требование охватывает всю спорную
часть. Путь для сохранения при ликвидации должника проверяется отдельно
от соблюдения срока самого поручительства по п. 6 ст. 367. -/
structure Filing (Id Party : Type) where
  debt : Id
  undertaking : Id
  claimant : Party
  respondent : Party
  atTime : Moment
  route : FilingRoute
  principalClaimed : Nat

inductive EndEvent where
  | none
  | debtDischarged (day : Nat)
  | loanContractTerminated (day : Nat)
  | debtorLiquidated (atTime : Moment)

structure CreditorClaims (Party : Type) where
  onDebtor : Option (Obligation Party Nat)
  onSurety : Option (Obligation Party Nat)

/-- Границы, полученные по всем подходящим искам. concurrent учитывает
требования, порядок которых относительно ликвидации ещё не установлен. -/
def resolveFiledPrincipal (collectible lower upper concurrent : Nat) : Except EndIssue Nat :=
  if min collectible lower = min collectible (upper + concurrent) then .ok (min collectible lower)
  else if min collectible upper < min collectible (upper + concurrent) then .error .simultaneousEvents
  else .error .filingScopeUnresolved

/-- Простая форма иска содержит только сумму. Для каждого иска оцениваем,
сколько ранее предъявленного капитала могло остаться после платежей. По
нескольким искам их предметы могут пересекаться. Точная разбивка по взносам
и платежам доступна в Surety.Lifecycle. -/
private def survivingPrincipal [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party)
    (cut : Moment) (asOf collectible : Nat) (filings : List (Filing Id Party)) : Except EndIssue Nat := do
  let t := f.terms
  let loan := postedInstallments f.loan f.journal
  let paid := totalBy loan.payments asOf
  let mut lower := 0
  let mut upper := 0
  let mut concurrent := 0
  for suit in filings do
    if suit.debt != loan.id || suit.undertaking != t.id || suit.claimant != t.creditor ||
        suit.respondent != t.surety || suit.route = .informalDemand || cut.before suit.atTime ||
        suit.atTime.day < t.effectiveFrom || !t.activeOn suit.atTime.day then continue
    let day := suit.atTime.day
    -- Взнос со сроком в день подачи ещё не просрочен. У платежей того же
    -- дня в простом журнале нет отметки об очерёдности относительно иска.
    let prior := loanPosition loan f.status f.calendar (day - 1)
    let claimed := if day = 0 then 0 else min suit.principalClaimed prior.due
    if suit.atTime = cut then
      concurrent := concurrent + claimed
    else
      let laterPayments := paid - totalBy loan.payments (day - 1)
      lower := max lower (claimed - laterPayments)
      upper := upper + claimed
  resolveFiledPrincipal collectible lower upper concurrent

/-- Суд признал недействительным конкретное исполнение, основной долг
в этой сумме считается непогашенным. Индекс относится к неизменному
исходному журналу; два совпадающих по дате и сумме платежа различимы.
Возвращается срез для расчёта, исходный журнал сохраняется. -/
def RecoveryFile.afterAvoidance (f : RecoveryFile Id Party) [DecidableEq Id]
    (index : Fin f.journal.length) (decisionOn asOf : Nat) : Except EndIssue (RecoveryFile Id Party) := do
  let receipt := f.journal.get index
  if receipt.debt != f.loan.id || receipt.under.isSome || decisionOn < receipt.day then throw .receiptMismatch
  if asOf < decisionOn then return f
  return {f with journal := f.journal.take index.val ++ f.journal.drop (index.val + 1)}

/-- Заём уже выдан. При расторжении сохраняется установленная обязанность
вернуть капитал с указанным в деле сроком. При ликвидации рассматривается
часть, уже истребованная до исключения должника из ЕГРЮЛ; дополнительные
суммы, не охваченные предъявленным требованием, сюда не включаются. -/
def creditorClaims [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party) (asOf : Nat)
    (event : EndEvent) (filings : List (Filing Id Party) := []) (demand : DemandFacts := {})
    (hearing : Option (Hearing Id Party) := none) (order := Imputation.unsecuredFirst) :
    Except EndIssue (CreditorClaims Party) := do
  let a := f.loan
  let t := f.terms
  if !t.selects a.id a.debtor a.creditor then throw .debtMismatch
  let main := (loanPosition (postedInstallments a f.journal) f.status f.calendar asOf).claim id
  let amount ← f.collectiblePrincipal asOf demand hearing order
  let s := Money.paymentDuty t.surety t.creditor id amount
  match event with
  | .debtDischarged day => if day ≤ asOf then return ⟨none,none⟩
  | .debtorLiquidated ended =>
    if ended.day ≤ asOf then
      if amount = 0 then return ⟨none,none⟩
      let preserved ← survivingPrincipal f ended asOf amount filings
      return ⟨none,Money.paymentDuty t.surety t.creditor id preserved⟩
  | .none | .loanContractTerminated _ => pure ()
  return ⟨main,s⟩

/-- После ликвидации при пустом списке предъявлений и успешной оценке
долга у кредитора не остаётся ни одного из двух требований. -/
theorem liquidationWithoutFilings [DecidableEq Id] [DecidableEq Party]
    (f : RecoveryFile Id Party) (asOf amount : Nat) (cut : Moment)
    (d : DemandFacts) (hearing : Option (Hearing Id Party)) (order : Imputation)
    (same : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true)
    (ended : cut.day ≤ asOf) (assessed : f.collectiblePrincipal asOf d hearing order = .ok amount) :
    creditorClaims f asOf (.debtorLiquidated cut) [] d hearing order = .ok ⟨none,none⟩ := by
  by_cases zero : amount = 0 <;>
    simp [creditorClaims, same, ended, assessed, zero, survivingPrincipal, resolveFiledPrincipal,
      bind, pure, Except.bind, Except.pure, Money.paymentDuty]

/-- Один надлежащий иск по просроченному капиталу до ликвидации.
Без последующих платежей сохраняется предъявленная часть, ограниченная
просрочкой на дату иска и взыскиваемым остатком на дату оценки. -/
theorem liquidationWithOneFiling [DecidableEq Id] [DecidableEq Party]
    (f : RecoveryFile Id Party) (asOf amount : Nat) (cut : Moment) (s : Filing Id Party)
    (d : DemandFacts) (hearing : Option (Hearing Id Party)) (order : Imputation)
    (same : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true)
    (ended : cut.day ≤ asOf) (assessed : f.collectiblePrincipal asOf d hearing order = .ok amount)
    (debt : s.debt = f.loan.id) (instrument : s.undertaking = f.terms.id)
    (claimant : s.claimant = f.terms.creditor) (respondent : s.respondent = f.terms.surety)
    (route : s.route ≠ .informalDemand) (before : cut.before s.atTime = false)
    (distinct : s.atTime ≠ cut) (day : s.atTime.day ≠ 0)
    (effective : f.terms.effectiveFrom ≤ s.atTime.day) (active : f.terms.activeOn s.atTime.day = true)
    (payments : totalBy (postedInstallments f.loan f.journal).payments asOf =
      totalBy (postedInstallments f.loan f.journal).payments (s.atTime.day - 1)) :
    let prior := loanPosition (postedInstallments f.loan f.journal) f.status f.calendar (s.atTime.day - 1)
    creditorClaims f asOf (.debtorLiquidated cut) [s] d hearing order =
      .ok ⟨none, Money.paymentDuty f.terms.surety f.terms.creditor id
        (min amount (min s.principalClaimed prior.due))⟩ := by
  have idEq : (postedInstallments f.loan f.journal).id = f.loan.id := rfl
  by_cases zero : amount = 0 <;>
    simp [creditorClaims, same, ended, assessed, zero, survivingPrincipal, resolveFiledPrincipal,
      debt, instrument, claimant, respondent, route, before, distinct, day, Nat.not_lt.mpr effective,
      active, payments, idEq, bind, pure, Except.bind, Except.pure, Money.paymentDuty,
      List.forIn, List.forIn.loop]

end Obligations.Surety
