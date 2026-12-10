import Obligations.DebtAssumptionDefences
import Obligations.SuretyChange

/-! Сарбаш, гл. 4, § 14, п. 1. Права кредитора из того же обязательства. -/
namespace Obligations.DebtAssumption
open Surety (Moment)
variable {Key Party Item Act : Type}

inductive RightKind (Key : Type) where
  | act (id : Key) | interest (period : Key) | acceleration (clause : Key)
  deriving DecidableEq

inductive ExceptionBasis where | statute | contract | nature deriving DecidableEq

/-- Установленное исключение именно в отношении нового должника.
Ключ процентного периода определяет, каких начислений касается оговорка. -/
structure Exclusion (Key : Type) where
  right : RightKind Key
  basis : ExceptionBasis
  effective : Moment
  known : Moment

structure Rights (Key Party : Type) where
  ref : Ref Key Party
  excluded : List (Exclusion Key) := []

private def Rights.includes [DecidableEq Key] [DecidableEq Party] (rights : Rights Key Party)
    (ref : Ref Key Party) (right : RightKind Key) (cut asOf : Moment) : Except Problem Bool := do
  if ref != rights.ref then throw .scope
  let rows := rights.excluded.filter (fun e => e.right == right && !cut.before e.effective)
  if rows.any (fun e => !asOf.before e.known) then return false
  if !rows.isEmpty then throw .evidence
  return true

/-- Исходная самостоятельная обязанность, например передать документы.
Исполнение оценивается по этому действию, независимо от остатка цены. -/
structure SideDuty (Key Party Act : Type) where
  contract : Key
  debt : Key
  id : Key
  duty : Obligation Party Act
  due : Moment
  performed : Option Moment := none

def File.incomingAct [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (rights : Rights Key Party) (side : SideDuty Key Party Act) (cut asOf : Moment) :
    Except Problem (Option (Obligation Party Act)) := do
  let (_,d) ← f.atTime cut asOf
  let r := f.agreement.ref
  if rights.ref != r || side.contract != r.contract || side.debt != r.debt then throw .scope
  let (_,owed) ← f.agreement.duties d side.duty
  if owed.isNone || cut.before side.due || side.performed.any (fun t => !cut.before t) then return none
  return if ← rights.includes r (.act side.id) cut asOf then owed else none

structure EarlyCall (Key Party : Type) where
  contract : Key
  debt : Key
  clause : Key
  creditor : Party
  recipient : Party
  /-- Установленное основание досрочного требования по данному условию. -/
  trigger : Option Moment
  sent : Moment
  delivery : IndependentGuarantee.Presentation.Delivery
  proved : Moment
  allowance : PerformanceTerm.Allowance

/-- Проверяем требование к новому должнику. Учитывается и досрочность,
которая уже наступила в отношениях кредитора с прежним должником. -/
def File.incomingPrincipal [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (rights : Rights Key Party) (call : Option (EarlyCall Key Party)) (cut asOf : Moment) (perform : Item → Nat → Act) :
    Except Problem (Option (Obligation Party Act)) := do
  let base ← f.claims cut asOf perform
  let r := f.agreement.ref
  if rights.ref != r then throw .scope
  if !base.mode.owesIncoming || base.remaining == 0 || base.incomingMaturity != .notDue then return base.againstIncoming
  let some c := call | return base.againstIncoming
  if c.contract != r.contract || c.debt != r.debt || c.creditor != r.creditor then throw .scope
  if !c.trigger.any (fun t => !c.sent.before t) then return none
  if c.sent.before f.debt.time then throw .custody
  let some when ← deliveryAt c.sent c.delivery c.proved cut asOf | return none
  let atCall ← f.agreement.decide f.facts when asOf
  if c.recipient == r.incoming then
    if !atCall.mode.owesIncoming || !(← rights.includes r (.acceleration c.clause) when asOf) then return none
  else if c.recipient != r.original || atCall.mode != .originalOnly then return none
  let last := (c.allowance.window f.debt.exercise.calendar when.day).last
  -- Окончание срока, включая правило немедленного исполнения, уже вычислено.
  let accelerated := {f.debt.exercise with maturity := PerformanceTerm.Term.fixed ⟨last,last,Nat.le_refl _⟩,calendar := {}}
  let revised := {f with debt := {f.debt with exercise := accelerated}}
  return (← revised.claims cut asOf perform).againstIncoming

structure InterestPeriod (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  /-- Установленный неоплаченный остаток по процентам на начало периода. -/
  openingInterest : Nat := 0
  fromExclusive : Nat
  through : Nat
  fixing : Nat
  regime : InterestForUse.Regime
  calendar : Nat → InterestForUse.Day
  rounding : CurrencyClause.Rounding := .exact
  /-- Самостоятельный срок платежа по этому периоду и возражение нового ответчика. -/
  exercise : ClaimTransfer.ExerciseTerms

structure InterestPosition (Party Act : Type) where
  accrued : Nat
  paid : Nat
  againstIncoming : Option (Obligation Party Act)

def File.interestPosition [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (rights : Rights Key Party) (p : InterestPeriod Key Party) (cut asOf : Moment) (perform : Item → Nat → Act) :
    Except Problem (InterestPosition Party Act) := do
  let (_,decision) ← f.atTime cut asOf
  let r := f.agreement.ref
  if p.ref != r || rights.ref != r || !f.debt.claim.monetary then throw .scope
  if p.through < p.fromExclusive || cut.day < p.fromExclusive || p.fromExclusive < f.debt.time.day then throw .chronology
  let last := min p.through (if cut.withinDay < p.fixing then cut.day-1 else cut.day)
  let mut total := CurrencyClause.Nominal.whole p.openingInterest
  for day in [p.fromExclusive+1:last+1] do
    let (state,_) ← f.atTime ⟨day,p.fixing⟩ asOf
    let daily ← (InterestForUse.interestOnDay state.account.remaining p.regime (p.calendar day)).mapError Problem.interest
    total := InterestForUse.add total daily
  let .ok gross := total.quote .one p.rounding | throw (.interest .roundingNeeded)
  let mut paid := 0
  for row in ← f.rows cut do
    if let .interestPaid id payer recipient item units := row.event then
      if id == p.id && row.time.day > p.fromExclusive then
        if recipient != r.creditor || payer == r.creditor || item != f.debt.claim.item then throw .wrongReceipt
        paid := paid+units
  let remaining := gross-paid
  if !decision.mode.owesIncoming || remaining == 0 then return ⟨gross,paid,none⟩
  if !(← rights.includes r (.interest p.id) cut asOf) then return ⟨gross,paid,none⟩
  let status := p.exercise.onDay cut.day
  if status == .evidenceMissing then throw .evidence
  let duty := Money.paymentDuty r.incoming r.creditor (perform f.debt.claim.item) (if status == .enforceable then remaining else 0)
  return ⟨gross,paid,duty⟩

end Obligations.DebtAssumption
