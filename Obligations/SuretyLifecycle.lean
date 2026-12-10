import Obligations.SuretyChange

/-! Глава 3, § 12. Обе стороны займа, расчёт по отдельным взносам,
сроки поручительства и одна совокупная предельная сумма выплат. -/
namespace Obligations.Surety
namespace Lifecycle
open Deadline Change Security
variable {Id Party : Type}

structure Tranche where
  number : Nat
  initial : Conditions
  change : Option Amendment := none
  acceleration : Option Acceleration := none
  /-- Конец периода начисления платы за пользование включительно. В данном
  расчёте вся плата за расчётный период причитается вместе с этим взносом. -/
  interestThrough : Nat

def Tranche.windowAt (t : Tranche) (cal : PerformanceTerm.Calendar) (signed : Date)
    (duration : Duration) (day : Nat) : Window :=
  window cal signed (reading t.initial t.change day day).surety.maturity.clock duration

theorem accelerationPreservesDeadline (t : Tranche) (acc : Option Acceleration)
    (cal : PerformanceTerm.Calendar) (signed : Date) (duration : Duration) (day : Nat) :
    ({t with acceleration := acc}).windowAt cal signed duration day = t.windowAt cal signed duration day := rfl

structure Posting (Id : Type) where
  number : Option Nat
  receipt : Receipt Id

structure Loan (Id Party : Type) where
  key : Id
  originalDebtor : Party
  creditor : Party
  terms : Terms Id Party
  opened : Date
  signed : Date
  tranches : List Tranche
  ledger : List (Posting Id)
  duration : Duration := .absent
  calendar : PerformanceTerm.Calendar := {}
  succession : Succession Party := .none
  refusals : List (Refusal Party) := []
  endEvent : EndEvent := .none
  filings : List (Submission Id Party) := []
  rounding : CurrencyClause.Rounding := .exact

inductive Problem where
  | surety (why : Issue) | loanMismatch | notContract | trancheRepeated | invalidPosting
  | allocationRequired | interestAllocationRequired | dateMismatch | roundingRequired | interestError
  | changeAfterExpiry
  deriving DecidableEq

private def Loan.paid (l : Loan Id Party) [DecidableEq Id] (number : Nat) (c : Component) (day : Nat)
    (byThisSurety := false) : Nat :=
  l.ledger.foldl (fun total p => if p.number = some number && p.receipt.debt = l.key &&
      p.receipt.part = c && p.receipt.day ≤ day && (!byThisSurety || p.receipt.under = some l.terms.id)
    then total + p.receipt.amount else total) 0

/-- Поступления до увеличения долга погашали прежний капитал. Из более
поздних платежей выплата самого поручителя идёт в обеспеченную часть,
а платёж заёмщика по общему правилу — сначала в необеспеченную (§ 12, п. 1).
Разметка сохраняет номера непогашенных единиц для частичного иска. -/
private def paymentBand (face covered beforeChange received sinceChangeBySurety : Nat) : Band :=
  let limit := min face covered
  let secured := limit - beforeChange
  let parts : PrincipalParts := ⟨secured, (face - beforeChange) - secured⟩
  let bySurety := parts.apply sinceChangeBySurety .securedFirstByAgreement
  let byOthers := bySurety.remaining.apply (received - beforeChange - sinceChangeBySurety)
  ⟨limit - byOthers.remaining.secured, limit⟩

private def Loan.principalBand [DecidableEq Id] (l : Loan Id Party) (t : Tranche)
    (r : Reading) (through : Nat) : Band :=
  let priorDay := t.change.bind fun a => if a.effectiveOn = 0 then none else some (min through (a.effectiveOn-1))
  let before := fun (own : Bool) => priorDay.elim 0 (fun d => l.paid t.number .principal d own)
  paymentBand r.debtor.principal r.surety.principal (before false) (l.paid t.number .principal through)
    (l.paid t.number .principal through true - before true)

private def Loan.validate [DecidableEq Id] [DecidableEq Party] (l : Loan Id Party) : Except Problem Unit := do
  l.terms.check |>.mapError Problem.surety
  if !l.terms.selects l.key l.originalDebtor l.creditor then throw .loanMismatch
  let mut ids := []
  for t in l.tranches do
    if ids.contains t.number then throw .trancheRepeated
    ids := t.number :: ids
  for p in l.ledger do
    if p.receipt.debt = l.key then
      if !p.number.any ids.contains then throw .invalidPosting
    else if p.number.isSome then throw .invalidPosting

/-- Прямой вход из существующего дела. У одного взноса все поступления
привязываются автоматически. У нескольких взносов каждая строка журнала
сопоставляется с установленными долями; сумма и плательщик сохраняются.
Нумерация объединённого журнала начинается с payments основного займа. -/
def fromFile [DecidableEq Id] [DecidableEq Party] (f : RecoveryFile Id Party) (opened signed : Date)
    (tranches : List Tranche) (allocation : Nat → List (Nat × Nat) := fun _ => []) :
    Except Problem (Loan Id Party) := do
  match f.status with | .binding => pure () | .invalid _ => throw .notContract
  if f.loan.openedOn != opened.serial then throw .dateMismatch
  let schedule := tranches.map fun t => (t.initial.maturity.last,t.initial.principal)
  if schedule != f.loan.schedule.map (fun r => (some r.day,r.amount)) then throw .loanMismatch
  let existing := f.loan.payments.map (fun r => Receipt.mk f.loan.id r.day .principal r.amount none)
  let mut tagged := []
  for (index,r) in (existing ++ f.journal).enum do
    if r.debt != f.loan.id then tagged := ⟨none,r⟩ :: tagged
    else
      let parts := match tranches with | [t] => [(t.number,r.amount)] | _ => allocation index
      if parts.foldl (fun sum pair => sum + pair.2) 0 != r.amount ||
          parts.any (fun p => !tranches.any (fun t => t.number = p.1)) then throw .allocationRequired
      for (number,amount) in parts do tagged := ⟨some number,{r with amount := amount}⟩ :: tagged
  let l : Loan Id Party := {
    key := f.loan.id, originalDebtor := f.loan.debtor, creditor := f.loan.creditor, terms := f.terms
    opened, signed, tranches, ledger := tagged.reverse, calendar := f.calendar}
  l.validate
  return l

private def Loan.interest [DecidableEq Id] (l : Loan Id Party) (t : Tranche) (asOf : Nat)
    (forSurety : Bool) : Except Problem Nat := do
  let finish := min asOf t.interestThrough
  if finish ≤ l.opened.serial || (t.initial.annualBps = 0 && !t.change.any (fun a => a.revised.annualBps > 0))
    then return 0
  let exact ← (InterestForUse.accrueDays l.opened.serial finish fun day => do
    let r := reading t.initial t.change day asOf
    let rate := if forSurety then min r.debtor.annualBps r.surety.annualBps else r.debtor.annualBps
    let base := if forSurety then
        let band := l.principalBand t r (day-1)
        band.past - band.first
      else r.debtor.principal - l.paid t.number .principal (day-1)
    return InterestForUse.dailyAmount base rate (if leap (yearAt day) then .leap else .common)
    ).mapError (fun _ => Problem.interestError)
  let .ok whole := exact.quote .one l.rounding | throw .roundingRequired
  return whole

structure Amounts where
  principal : Nat := 0
  interest : Nat := 0
  deriving DecidableEq

def Amounts.total (a : Amounts) := a.principal + a.interest

/-- При денежном предложении проверяем сумму по тем же записям о платежах,
что и основной долг. Надлежащая досрочность при предложении всего остатка
должна быть установлена отдельно в otherwiseProper. -/
private def Loan.refusedProperMoney [DecidableEq Id] [DecidableEq Party] (l : Loan Id Party)
    (r : Refusal Party) (number day : Nat) : Except Problem Bool := do
  let .money _ required := r.content | return false
  let debtor := (l.succession.atDay l.originalDebtor r.offeredOn).debtor
  if r.offeredOn < max l.opened.serial (max l.signed.serial l.terms.effectiveFrom) ||
      !r.ends debtor l.creditor l.terms.surety number day then return false
  let mut full := 0
  let mut matured := 0
  for t in l.tranches do
    if !r.affectedTranche.any (· != t.number) then
      let position := reading t.initial t.change r.offeredOn r.offeredOn
      let principal := position.debtor.principal - l.paid t.number .principal r.offeredOn
      let interest := (← l.interest t r.offeredOn false) - l.paid t.number .interest r.offeredOn
      let amount := principal + interest
      full := full + amount
      if (position.dueDates t.acceleration r.offeredOn).debtor.any (· ≤ r.offeredOn) then
        matured := matured + amount
  return required = matured || required = full

structure Slice where
  actual : Amounts
  confirmed : Amounts
  unresolved : Amounts
  deadline : Window

def Loan.slice [DecidableEq Id] [DecidableEq Party] (l : Loan Id Party) (t : Tranche) (day : Nat) :
    Except Problem Slice := do
  -- После ликвидации считаем предъявленную часть ранее созревшего долга;
  -- последующие поступления продолжают уменьшать обе позиции.
  let cut := match l.endEvent with | .debtorLiquidated whenAt => some whenAt | _ => none
  let factsOn := cut.elim day (fun m => min day m.day)
  let r := reading t.initial t.change factsOn factsOn
  let due := r.dueDates t.acceleration factsOn
  let w := t.windowAt l.calendar l.signed l.duration factsOn
  let mut result : Slice := ⟨{},{},{},w⟩
  if let .debtDischarged ended := l.endEvent then
    if ended ≤ day then return result
  if let some a := t.change then
    let original := window l.calendar l.signed t.initial.maturity.clock l.duration
    let lateApproval := a.specific.any (fun yes => original.last < yes.receivedOn && yes.receivedOn ≤ factsOn)
    if a.effectiveOn ≤ factsOn && original.last < factsOn && (original.last < a.effectiveOn || lateApproval) &&
        (original.last < w.last || t.initial.principal < r.surety.principal || t.initial.annualBps < r.surety.annualBps)
      then throw .changeAfterExpiry
  if factsOn < l.opened.serial || !due.debtor.any (· ≤ factsOn) then return result
  let paid := l.paid t.number .principal day
  let paidInterest := l.paid t.number .interest day
  let actualInterest ← l.interest t factsOn false
  result := {result with actual := ⟨r.debtor.principal - paid,actualInterest - paidInterest⟩}
  if factsOn < l.signed.serial || !due.surety.any (· < factsOn) then return result
  let parties := l.succession.atDay l.originalDebtor day
  if parties.standing != .continues then return result
  for event in l.refusals do
    if ← l.refusedProperMoney event t.number day then return result
  let filingTerms := {l.terms with effectiveFrom := max l.signed.serial l.terms.effectiveFrom}
  let capital := protection filingTerms l.key t.number .principal (l.principalBand t r day)
    w day l.filings cut
  let interest ← l.interest t factsOn true
  if interest != actualInterest && l.terms.covers .interest &&
      l.paid t.number .interest (min day (t.interestThrough-1)) > 0 then throw .interestAllocationRequired
  let interestBand := paymentBand actualInterest interest 0 paidInterest (l.paid t.number .interest day true)
  let use := protection filingTerms l.key t.number .interest interestBand w day l.filings cut
  return {result with confirmed := ⟨capital.confirmed,use.confirmed⟩, unresolved := ⟨capital.undecided,use.undecided⟩}

structure Outcome (Party : Type) where
  onDebtor : Option (Obligation Party Nat)
  onSurety : Option (Obligation Party Nat)
  /-- Дополнительная сумма, для которой требуется процессуальная квалификация. -/
  unresolved : Nat
  standing : Standing

def Loan.claims [DecidableEq Id] [DecidableEq Party] (l : Loan Id Party) (day : Nat)
    (demand : DemandFacts := {}) (hearing : Option (Hearing Id Party) := none)
    (loss : Option (Id × Impairment) := none) : Except Problem (Outcome Party) := do
  l.validate
  let mut main := 0
  let mut firm := Amounts.mk 0 0
  let mut possible := Amounts.mk 0 0
  for t in l.tranches do
    let a ← l.slice t day
    main := main + a.actual.total
    firm := ⟨firm.principal + a.confirmed.principal,firm.interest + a.confirmed.interest⟩
    possible := ⟨possible.principal + a.confirmed.principal + a.unresolved.principal,
      possible.interest + a.confirmed.interest + a.unresolved.interest⟩
  let p := l.succession.atDay l.originalDebtor day
  let liquidated := match l.endEvent with | .debtorLiquidated cut => decide (cut.day ≤ day) | _ => false
  let mainClaim := if liquidated then none else Money.paymentDuty p.debtor l.creditor id (p.estateCap.elim main (min main))
  if p.standing != .continues then return ⟨mainClaim,none,0,p.standing⟩
  let terms := {l.terms with debtor := p.debtor}
  let journal := l.ledger.map Posting.receipt
  -- Debt.covered вычитает уже уплаченные проценты. Здесь обе суммы уже
  -- очищены от платежей, поэтому восстанавливаем его входную базу один раз.
  let paidInterest := received journal day (fun r => r.debt = l.key && r.part = .interest)
  let assess := fun (net : Amounts) =>
    let d : Debt Id Party := ⟨l.key,p.debtor,l.creditor,net.principal,{interest := net.interest + paidInterest},demand⟩
    (terms.amount day [d] journal loss hearing).mapError Problem.surety
  let known ← assess firm
  let upper ← if possible = firm then pure known else assess possible
  return ⟨mainClaim,Money.paymentDuty terms.surety l.creditor id known,upper-known,p.standing⟩

end Lifecycle
end Obligations.Surety
