import Obligations.AssignmentWarranty

/-! § 11, пп. 1 и 3. Возврат полученного, дополнительные убытки и отдельное
поручительство цедента. Все результаты возвращают обычную обязанность модели. -/
namespace Obligations.ClaimTransfer.Warranty
open Surety (Moment)
variable {Key Party Item Act E : Type}

inductive Refund where
  | allForSingleRight
  /-- Установленная часть фактически переданного с учётом сохранённой ценности
  и распределения общей цены между правами. -/
  | attributed (amount : Nat)
  /-- Установлена пропорциональная оценка единственного права и точная делимость. -/
  | proportional (affected whole : Nat)
  deriving DecidableEq

structure Assessment (Key : Type) where
  cause : Reason Key
  effective : Moment
  knownOn : Moment
  refund : Refund

/-- Установлено окончательное снижение ценности права пропорционально
недопоставке. Количество поставленного берётся из первичного журнала гл. 2.
Одна просрочка поставки такого вывода не даёт. -/
def Case.deliveryAssessment [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (source : Key) (g : Defences.Ground Key Party) (trade : ReciprocalPerformance.Exchange Party Act)
    (history : ReciprocalPerformance.Journal) (fixed known : Moment) (finalProportionalReduction : Bool) :
    Except Problem (Assessment Key) := do
  let some r := c.book.rights.find? (fun x => x.claim.id == c.right) | throw .source
  if source != r.contract || trade.customer != r.claim.debtor || trade.provider != r.claim.creditor ||
      r.claim.quantity != trade.total .customer || !r.claim.monetary ||
      (c.book.limits c.right).scope.principal != .whole then throw .scope
  if !finalProportionalReduction || (c.objectionEvidence g true known).isNone then throw .evidence
  if known.before fixed || fixed.before g.arisen then throw .chronology
  let missing := ReciprocalPerformance.remaining trade history .provider fixed.day
  return ⟨.objection g.id,fixed,known,.proportional missing trade.count⟩

structure Loss (Key Item : Type) where
  cause : Reason Key
  item : Item
  knownOn : Moment
  actual : Nat
  withoutBreach : Nat
  includedInRefund : Nat := 0
  deriving DecidableEq

def Loss.increment (x : Loss Key Item) := x.actual-x.withoutBreach-x.includedInRefund

inductive Head (Key : Type) where | price | damage (cost : Key) deriving DecidableEq
structure Restored (Key Party Item : Type) where
  head : Head Key
  payer : Party
  recipient : Party
  item : Item
  units : Nat
  deriving DecidableEq

structure Remedies (Key Party Item : Type) where
  deal : Key
  version : Key
  right : Key
  buyer : Party
  seller : Party
  currency : Item
  completeThrough : Moment
  assessment : Option (Assessment Key) := none
  losses : List (Entry Key (Loss Key Item)) := []
  restored : List (Entry Key (Restored Key Party Item)) := []

structure Recovery (Item : Type) where
  returnItem : Option Item
  returnDue : Nat
  lossCurrency : Item
  lossDue : Nat
  deriving DecidableEq

/-- Здесь все проводки одного среза складываются независимо от порядка. -/
private def unique [DecidableEq Key] [DecidableEq E] (rows : List (Entry Key E)) (id : Key)
    (cut : Moment) : Except Problem (List (Entry Key E)) := do
  let applicable := (rows.filter (fun x => x.right == id && !cut.before x.time)).eraseDups
  let ids := applicable.map Entry.id
  if ids.eraseDups.length != ids.length then throw .settlement
  return applicable

def Case.recovery [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (d : Remedies Key Party Item) (cut asOf : Moment) : Except Problem (Recovery Item) := do
  let b := c.book
  if d.deal != c.deal || d.version != c.version || d.right != c.right || d.seller != b.contract.assignor ||
      d.buyer != b.contract.assignee then throw .source
  let reviewed ← c.review cut asOf
  let result : Recovery Item := ⟨b.contract.basis.unit,0,d.currency,0⟩
  if reviewed.breaches.isEmpty then return result
  if d.completeThrough.before asOf then throw .evidence
  let (_,price) ← (b.opening cut asOf).mapError Problem.bargain
  let some p := price | throw .source
  let mut gross := 0
  let mut refundFrom := none
  if p.received > 0 then
    let some a := d.assessment | throw .allocation
    if a.knownOn.before a.effective || asOf.before a.knownOn || cut.before a.effective then throw .allocation
    let some onset := reviewed.breaches.lookup a.cause | throw .allocation
    if a.effective.before onset then throw .allocation
    gross ← match a.refund with
      | .allForSingleRight => do
        if b.contract.description.selection != .named c.right then throw .allocation
        pure p.received
      | .proportional affected whole => do
        if b.contract.description.selection != .named c.right || whole == 0 || affected > whole ||
            (p.received*affected)%whole != 0 then throw .allocation
        pure (p.received*affected/whole)
      | .attributed n => do
        if n > p.received then throw .allocation
        pure n
    refundFrom := some onset
  let mut losses : List (Key × (Moment × Nat)) := []
  for row in ← unique d.losses c.right cut do
    let x := row.event
    if asOf.before x.knownOn then continue
    let some onset := reviewed.breaches.lookup x.cause | continue
    if row.time.before onset || x.knownOn.before row.time || x.item != d.currency ||
        x.includedInRefund > x.actual-x.withoutBreach then throw .loss
    losses := (row.id,(row.time,x.increment)) :: losses
  let repayments ← unique d.restored c.right cut
  let mut returned := 0
  let mut paidLosses : List (Key × Nat) := []
  for row in repayments do
    let x := row.event
    if x.payer != d.seller || x.recipient != d.buyer then throw .settlement
    match x.head with
    | .price =>
      if result.returnItem != some x.item || !refundFrom.any (fun t => !row.time.before t) then throw .settlement
      returned := returned+x.units
    | .damage id =>
      let some (time,amount) := losses.lookup id | throw .settlement
      let paid := (paidLosses.lookup id).getD 0+x.units
      if row.time.before time || x.item != d.currency || paid > amount then throw .settlement
      paidLosses := (id,paid) :: paidLosses.filter (fun entry => entry.1 != id)
  if returned > gross then throw .settlement
  let netLoss := losses.foldl (fun total (id,x) => total+(x.2-(paidLosses.lookup id).getD 0)) 0
  return {result with returnDue := gross-returned,lossDue := netLoss}

def Recovery.duties (r : Recovery Item) (seller buyer : Party) (act : Item → Nat → Act) :=
  (r.returnItem.bind (fun i => Money.paymentDuty seller buyer (act i) r.returnDue),
   Money.paymentDuty seller buyer (act r.lossCurrency) r.lossDue)

theorem lossLimitedToAdditionalCost (x : Loss Key Item) : x.increment ≤ x.actual-x.withoutBreach :=
  Nat.sub_le ..

/-- Отдельное поручительство за основной долг по одному денежному требованию.
Выплаты по нему указаны ссылками на принятые проводки основного журнала. -/
def Case.suretyPrincipal [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (terms : Option (Surety.Terms Key Party)) (cut asOf : Moment)
    (paidUnder : List Key := []) (demand : Surety.DemandFacts := {}) (hearing : Option (Surety.Hearing Key Party) := none)
    (paidOtherwise : List Key := []) (debtorFindings : List (Priority.DebtorFinding Key Party) := []) :
    Except Problem (Option (Obligation Party Nat)) := do
  let some t := terms | return none
  let b := c.book
  let some r := b.rights.find? (fun x => x.claim.id == c.right) | return none
  if t.surety != b.contract.assignor || t.creditor != b.contract.assignee || t.debtor != r.claim.debtor then throw .source
  let .specified secured := t.scope | throw .scope
  if secured != c.right || !r.claim.monetary then throw .scope
  let review ← c.review cut asOf
  if review.phase != .reviewed then return none
  let why := review.breaches.map Prod.fst ++ review.excluded
  if why.any (fun x => x matches .assignedEarlier _) then return none
  if why.any (fun x => x matches .invalid _) then throw .evidence
  -- При возражении нужен установленный судом объём соответствующей защиты.
  if why.any (fun x => x matches .objection _) && hearing.isNone then throw .evidence
  if hearing.any (fun h => h.secured != secured) then throw .source
  let p ← if c.rivals.isEmpty then (b.rightAt c.right cut asOf).mapError Problem.bargain else do
    let race : Priority.Race Key Party Item := ⟨r,b.history,b :: c.rivals⟩
    let some actual ← (race.positionAt cut asOf debtorFindings).mapError Problem.priority | return none
    if actual.holder != some t.creditor then return none
    pure actual
  if p.assigned == 0 || !p.finding.any Finding.passes then return none
  let status := r.exercise.onDay cut.day
  if status == .evidenceMissing then throw .evidence
  let previous := r.exercise.onDay (cut.day-1)
  if previous == .evidenceMissing then throw .evidence
  let overdue := if cut.day > 0 && previous == .enforceable && status == .enforceable then p.assigned else 0
  let prior := (b.upstream c.right).map (fun f => f.payments) |>.getD []
  let rows ← (rowsThrough c.right r.available cut (prior ++ b.history.payments) true).mapError (fun e => Problem.bargain (.core e))
  if paidUnder.any paidOtherwise.contains then throw .settlement
  if t.totalPaymentLimit.isSome then
    for row in rows do
      if let .paidForDebtor wire := row.event then
        if wire.payer == t.surety && wire.recipient == t.creditor && wire.quantity > 0 &&
            t.effectiveFrom ≤ row.time.day && !paidUnder.contains row.id && !paidOtherwise.contains row.id then throw .settlement
  let mut journal := []
  for key in paidUnder.eraseDups do
    let some row := rows.find? (fun e => e.id == key) | throw .settlement
    let .paidForDebtor wire := row.event | throw .settlement
    if wire.payer != t.surety || wire.recipient != t.creditor || wire.item != r.claim.item || row.time.day < t.effectiveFrom then throw .settlement
    journal := ⟨secured,row.time.day,.principal,wire.quantity,some t.id⟩ :: journal
  let debt : Surety.Debt Key Party := ⟨secured,r.claim.debtor,b.contract.assignee,overdue,{},demand⟩
  (t.claim cut.day [debt] journal none hearing).mapError Problem.surety

end Obligations.ClaimTransfer.Warranty
