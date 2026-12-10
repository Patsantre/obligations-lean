import Obligations.AssumedRights

/-! Сарбаш, гл. 4, § 14, пп. 2–3. Судьба действующего обеспечения
при освобождении прежнего должника. Размер покрытия относится к капиталу. -/
namespace Obligations.DebtAssumption
open Surety (Moment)
variable {Key Party Item : Type}

structure Permission (Key Party : Type) where
  security : Key
  transfer : Ref Key Party
  provider : Party
  creditor : Party
  /-- none — общие слова; названные лица образуют установленный круг. -/
  debtors : Option (List Party)
  effective : Moment
  known : Moment
  /-- Соглашение залогодержателя и залогодателя о сохранении залога по ст. 355. -/
  agreedWithCreditor : Bool := false

structure AssetMove (Key Party : Type) where
  ref : Ref Key Party
  property : Key
  fromParty : Party
  toParty : Party
  /-- Момент установленного перехода права на вещь по условиям перевода долга. -/
  passed : Moment
  known : Moment

/-- Установленный юридический эффект позднего отказа прежнего должника
для данного обеспечения, если к дате отказа оно уже могло прекратиться. -/
inductive LateRefusal where | unresolved | noInterruption | priorReleaseEffective deriving DecidableEq

structure SecurityFile (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  provider : Party
  asset : Option Key
  instrument : Security.Instrument Key
  validFrom : Moment
  /-- Иное состоявшееся прекращение, в том числе реализация всей вещи. -/
  ended : Option Moment := none
  permissions : List (Permission Key Party) := []
  moves : List (AssetMove Key Party) := []
  /-- Направление именно этому поручителю уведомления об этом переводе
  и установленный в деле последний день разумного срока ответа. -/
  suretyNotice : Option PerformanceTerm.Window := none
  lateRefusal : LateRefusal := .unresolved

inductive Support where
  | original | incoming | both | awaitingSurety | ended | notYetEffective | independentTerms
  deriving DecidableEq

structure Cover (Party : Type) where
  status : Support
  provider : Party
  principal : Nat
  deriving DecidableEq

private def SecurityFile.consent [DecidableEq Key] [DecidableEq Party] (c : SecurityFile Key Party)
    (start cut asOf : Moment) : Except Problem (Bool × Bool) := do
  let r := c.ref
  let surety := c.instrument.method == .surety
  let latest := if surety then cut else start
  let mut yes := false
  let mut possible := false
  for a in c.permissions do
    if a.security != c.id || a.transfer != r || a.provider != c.provider || a.creditor != r.creditor ||
        !a.debtors.any (·.contains r.incoming) || latest.before a.effective ||
        (c.instrument.method == .pledge && !a.agreedWithCreditor) then continue
    if surety && start.before a.effective && c.suretyNotice.any (fun w => w.last < a.effective.day) then continue
    if asOf.before a.known then possible := true else yes := true
  return (yes,possible)

private def SecurityFile.propertyPassed [DecidableEq Key] [DecidableEq Party] (c : SecurityFile Key Party)
    (start asOf : Moment) : Except Problem Bool := do
  let some asset := c.asset | return false
  let r := c.ref
  let moves := c.moves.filter (fun m => m.ref == r && m.property == asset && m.fromParty == r.original &&
    m.toParty == r.incoming && !start.before m.passed)
  if moves.any (fun m => m.known.before m.passed) then throw .chronology
  if moves.any (fun m => !asOf.before m.known) then return true
  if !moves.isEmpty then throw .evidence
  return false

/-- Один и тот же предел обеспечения при любом числе должников. original
означает обеспечение обязательства прежнего должника; both — распространение
на обоих в пределах одной суммы. -/
def File.securityAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (c : SecurityFile Key Party) (cut asOf : Moment) : Except Problem (Cover Party) := do
  let (s,decision) ← f.atTime cut asOf
  let r := f.agreement.ref
  if c.ref != r || c.instrument.securedId != r.debt || c.provider == r.creditor then throw .scope
  let result := fun status who qty => Cover.mk status who qty
  -- Об уже начисленной договорной неустойке как денежном требовании
  -- нельзя судить по судьбе отдельно предоставленного обеспечения.
  if c.instrument.method == .penalty then throw .qualification
  if cut.before c.validFrom then return result .notYetEffective c.provider 0
  if c.ended.any (fun t => !cut.before t) then return result .ended c.provider 0
  if c.instrument.method == .surety && (c.asset.isSome || c.provider == r.original) then throw .scope
  let position : Security.Position Key Party := ⟨r.debt,r.original,r.creditor,.contract,s.account.remaining,0,Nat.zero_le _⟩
  let backing := c.instrument.backing position
  if backing == .independentTerms then return result .independentTerms c.provider 0
  let .accessory _ amount := backing | return result .ended c.provider 0
  let some start := decision.effective | return result .original c.provider amount
  if start.before c.validFrom || c.provider == r.incoming then throw .qualification
  if c.instrument.method == .pledge && c.asset.isNone then throw .evidence
  if c.instrument.method == .surety && c.suretyNotice.any (fun w => w.first < start.day) then throw .chronology
  let mut kept := decision.mode.owesOriginal
  if decision.releaseDeclined && (← f.agreement.decide f.facts start asOf).mode == .replacement then
    match c.lateRefusal with
    | .unresolved => throw .qualification
    | .priorReleaseEffective => kept := false
    | .noInterruption => pure ()
  let passed ← if c.provider == r.original then c.propertyPassed start asOf else pure false
  let provider := if passed then r.incoming else c.provider
  if passed && !kept then return result .incoming provider amount
  let (yes,unknown) ← c.consent start cut asOf
  if kept then
    if unknown && !yes then throw .evidence
    return result (if yes then .both else .original) provider amount
  -- Сохранение залога, оставшегося у прежнего должника, возможно по
  -- соглашению о нём; одного намерения бывшего должника недостаточно.
  if c.provider == r.original && c.instrument.method != .pledge then return result .ended provider 0
  if yes then return result .incoming provider amount
  if unknown then throw .evidence
  if c.instrument.method == .surety then
    let change : Surety.Change.Transfer Party := {successor := r.incoming,effectiveOn := start.day,notice := c.suretyNotice}
    let parties := (Surety.Change.Succession.debtTransfer change).atDay r.original cut.day
    if parties.standing == .awaitingConsent then return result .awaitingSurety provider 0
  return result .ended provider 0

/-- Выручка от одной вещи за вычетом старших требований. Это доступное
покрытие; фактически зачисленный платёж регистрируется в общей выписке. -/
def File.pledgeProceeds [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (c : SecurityFile Key Party) (asset : Key) (value : Surety.Collateral) (cut asOf : Moment) :
    Except Problem Nat := do
  if c.instrument.method != .pledge || c.asset != some asset then throw .scope
  let cover ← f.securityAt c cut asOf
  return value.recoverable cover.principal

/-- Сумма иска по капиталу к ранее существовавшему поручителю. outsidePaid
— проверенная сумма выплат по этому поручительству до открытия выписки и
по другим составляющим, отсутствующим в её строках погашения капитала. -/
def File.thirdSurety [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (c : SecurityFile Key Party) (terms : Surety.Terms Key Party) (outsidePaid : Nat) (cut asOf : Moment)
    (demand : Surety.DemandFacts := {}) (hearing : Option (Surety.Hearing Key Party) := none) :
    Except Problem (Option (Obligation Party Nat)) := do
  let r := f.agreement.ref
  if !f.debt.claim.monetary || c.instrument.method != .surety || c.id != terms.id || c.provider != terms.surety ||
      terms.debtor != r.original || terms.creditor != r.creditor || terms.effectiveFrom != c.validFrom.day ||
      hearing.any (fun h => h.secured != r.debt) then throw .scope
  let .specified key := terms.scope | throw .scope
  if key != r.debt then throw .scope
  terms.check |>.mapError Problem.surety
  let cover ← f.securityAt c cut asOf
  if cover.principal == 0 then return none
  let (s,_) ← f.atTime cut asOf
  if terms.totalPaymentLimit.isSome && s.carriedWithoutCapacity.contains c.provider then throw .evidence
  let base := {f.debt.exercise with pleadedOn := none}
  let now := base.onDay cut.day
  let before := base.onDay (cut.day-1)
  if now == .evidenceMissing || before == .evidenceMissing then throw .evidence
  let overdue := if cut.day > 0 && now == .enforceable && before == .enforceable then cover.principal else 0
  let subject := if cover.status == .incoming then r.incoming else r.original
  let debt : Surety.Debt Key Party := ⟨key,subject,r.creditor,overdue,{},demand⟩
  let mut paid := []
  for entry in s.thirdSuretyPayments do
    if entry.payer != c.provider || entry.receipt.under != some c.id || entry.receipt.amount == 0 then continue
    let thenCover ← f.securityAt c entry.time asOf
    let matchesDebtor := (entry.forParty == r.original && (thenCover.status == .original || thenCover.status == .both)) ||
      (entry.forParty == r.incoming && (thenCover.status == .incoming || thenCover.status == .both))
    if !matchesDebtor then throw .wrongReceipt
    paid := entry.receipt :: paid
  let other := Surety.Receipt.mk key cut.day .principal outsidePaid (some c.id)
  ({terms with debtor := subject}).claim cut.day [debt] (other :: paid) none hearing |>.mapError Problem.surety

end Obligations.DebtAssumption
