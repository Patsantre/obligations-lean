import Obligations.AssignmentPriority
import Obligations.TransferredDefences
import Obligations.Surety

namespace Obligations.ClaimTransfer.Warranty
open Surety (Moment)
variable {Key Party Item Act : Type}

inductive Timing where
  | existing
  /-- Включительно. Последний момент указан в договоре или установлен как разумный. -/
  | future (last : Moment) (assigneeTakesNonOccurrenceRisk : Bool := false)
  deriving DecidableEq

inductive Reason (Key : Type) where
  | absent | unacquired | extinguished | unauthorized | assignedEarlier (firstDeal : Key) | insufficient
  | invalid (circumstance : Key) | objection (ground : Key) | promisedCondition (term : Key)
  deriving DecidableEq

structure Evidence (Key : Type) where
  deal : Key
  version : Key
  right : Key
  reason : Reason Key
  happened : Moment
  knownOn : Moment
  deriving DecidableEq

/-- Правовая оценка конкретного обстоятельства, вызвавшего недействительность.
В частности, оно может относиться к обеспечению либо к требованию процентов. -/
structure Exclusion (Key : Type) where
  reason : Reason Key
  businessForBothUnderlyingParties : Bool
  lawPermits : Bool
  appliesToInvalidity : Bool
  didNotKnowOrCouldNotKnow : Bool
  warnedOn : Option Moment := none

structure Case (Key Party Item : Type) where
  book : Bargain.Book Key Party Item
  /-- Индивидуализированное обязательство цедента по указанной редакции договора. -/
  deal : Key
  version : Key
  right : Key
  timing : Timing := .existing
  /-- Твёрдо обещанный остаток на дату передачи. Продажа всего фактического
  остатка не означает гарантии первоначального номинала. -/
  promisedUnits : Option Nat := none
  /-- Полнота первичных сведений о возникновении/приобретении именно этого права. -/
  inventoryThrough : Moment
  facts : List (Evidence Key) := []
  /-- Иные приобретатели от того же цедента, претендующие на то же право целиком. -/
  rivals : List (Bargain.Book Key Party Item) := []
  edition : Edition := .book2016
  /-- Оговорки в согласованной сторонами редакции договора. -/
  exclusions : List (Exclusion Key) := []
  acceptedObjections : List Key := []

inductive Problem where
  | bargain (why : Bargain.Problem) | future (why : Future.Problem) | priority (why : Priority.Problem)
  | surety (why : Surety.Issue) | scope | source | evidence | chronology | allocation | loss | settlement
  deriving DecidableEq

inductive Phase where | noContract | awaitingTransfer | awaitingFuture | reviewed deriving DecidableEq
structure Review (Key : Type) where
  phase : Phase
  /-- Для одного основания сохраняется первый установленный момент нарушения. -/
  breaches : List (Reason Key × Moment) := []
  excluded : List (Reason Key) := []
  deriving DecidableEq

private def record [DecidableEq Key] (out : Review Key) (why : Reason Key) (time : Moment) :=
  let stamp := ((out.breaches.lookup why).filter (fun old => old.before time)).getD time
  {out with breaches := (why,stamp) :: out.breaches.filter (fun x => x.1 != why)}

private def Case.excused [DecidableEq Key] (c : Case Key Party Item) (why : Reason Key) (atGrant : Moment) : Bool :=
  match why with
  | .objection id => c.acceptedObjections.contains id
  | .promisedCondition _ | .assignedEarlier _ => false
  | _ => c.edition == .sinceJune2018 && c.exclusions.any (fun x => x.reason == why &&
      x.businessForBothUnderlyingParties && x.lawPermits && x.appliesToInvalidity &&
      (x.didNotKnowOrCouldNotKnow || x.warnedOn.any (fun t => !atGrant.before t)))

private def Case.add [DecidableEq Key] (c : Case Key Party Item) (out : Review Key)
    (why : Reason Key) (time atGrant : Moment) :=
  if c.excused why atGrant then {out with excluded := (why :: out.excluded).eraseDups}
  else record out why time

private def Case.observed [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (r : Future.Right Key Party Item) (atTime asOf : Moment) :
    Except Problem (Bargain.Position Key Party Item) := do
  let b := c.book
  let before := fun (f : File Key Party Item) => {f with payments := f.payments.filter (fun e => e.time.before atTime)}
  let snapshot := {b with history := {b.history with payments := b.history.payments.filter (fun e => e.time.before atTime)},
                          upstream := fun id => (b.upstream id).map before}
  (snapshot.rightAt r.claim.id atTime asOf).mapError Problem.bargain

private def Case.titleAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (r : Option (Future.Right Key Party Item)) (atTime asOf : Moment) : Except Problem (Option (Reason Key)) := do
  let some r := r | return some .absent
  if atTime.before r.arose then return some .absent
  if c.book.contract.assignor != r.claim.creditor && (c.book.upstream c.right).isNone then return some .unauthorized
  let p ← c.observed r atTime asOf
  if !c.rivals.isEmpty then
    let race : Priority.Race Key Party Item := ⟨r,c.book.history,c.book :: c.rivals⟩
    let order ← (race.atTime atTime asOf).mapError Problem.priority
    if let some first := order.first then
      if first.recipient != c.book.contract.assignee && order.laterGrants.any (fun g => g.deal == c.deal) then
        return some (.assignedEarlier first.deal)
  if p.stage == .notArisen then return some .absent
  if p.stage == .notAcquired then return some .unacquired
  if p.finding == some .noExistingBalance then return some .extinguished
  if p.finding == some .lawProhibits || p.finding == some .personal ||
      p.finding == some .wrongRight then return some .unauthorized
  if p.stage == .outsideDescription then throw .scope
  if p.finding.any Finding.passes then
    return if c.promisedUnits.any (fun n => p.assigned+p.byIdentity < n) then some .insufficient else none
  -- Иные препятствия (например, порок формы акта) нуждаются в собственной квалификации.
  throw .evidence

private def Case.available [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (r : Future.Right Key Party Item) (cut : Moment) : Except Problem (Option Moment) := do
  let some prior := c.book.upstream c.right |
    return if r.claim.creditor == c.book.contract.assignor then some r.available else none
  if !r.matchesOpening prior || prior.proposal.move.toParty != c.book.contract.assignor then throw .source
  let stamp := prior.proposal.move.effective
  if cut.before stamp then return none
  let h := c.book.history
  let f := {prior with payments := prior.payments++h.payments,notices := prior.notices++h.notices,proofs := prior.proofs++h.proofs}
  let a ← (f.onTransfer).mapError (fun why => Problem.bargain (.core why))
  return if a.finding.passes then some stamp else none

def Case.review [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Problem (Review Key) := do
  let b := c.book
  if c.deal != b.contract.id || c.version != b.contract.version then throw .source
  let (ground,price) ← (b.opening cut asOf).mapError Problem.bargain
  let .binding agreed := ground | return ⟨.noContract,[],[]⟩
  let some (deal,release) ← (b.dealFor c.right ground price cut asOf).mapError Problem.bargain | throw .source
  let r := b.rights.find? (fun x => x.claim.id == c.right)
  if r.any (fun x => !deal.description.covers x) then throw .scope
  if r.isNone && deal.description.selection == .each then throw .scope
  if release.instrument == .priceUnknown then throw (.bargain .priceEvidence)
  let some ready ← (deal.releaseOn c.right b.history.register cut).mapError Problem.future | return ⟨.awaitingTransfer,[],[]⟩
  if cut.before ready then return ⟨.awaitingTransfer,[],[]⟩
  let mut checkTime := ready
  let mut chance := false
  if let .future last accepts := c.timing then
    if last.before agreed then throw .chronology
    let available ← match r with | none => pure none | some x => c.available x cut
    let lastDue := Future.later ready last
    let present := available.filter (fun stamp => !lastDue.before stamp)
    checkTime := (present.map (Future.later ready)).getD lastDue
    if cut.before checkTime then return ⟨.awaitingFuture,[],[]⟩
    chance := accepts && present.isNone
  if c.inventoryThrough.before checkTime then throw .evidence
  if !(← (b.history.register.identifies deal.id c.right deal.description.selection checkTime asOf).mapError Problem.future) then
    throw .scope
  let mut out : Review Key := {phase := .reviewed}
  if let some why ← c.titleAt r checkTime asOf then
    if !(chance && (why == .absent || why == .unacquired || why == .unauthorized)) then
      out := c.add out why checkTime checkTime
  for e in c.facts do
    if e.deal != c.deal || e.version != c.version || e.right != c.right || asOf.before e.knownOn || cut.before e.happened then continue
    if e.knownOn.before e.happened then throw .chronology
    if (e.reason matches .invalid _) && checkTime.before e.happened then throw .evidence
    unless e.reason matches .invalid _ | .objection _ | .promisedCondition _ do throw .evidence
    out := c.add out e.reason (Future.later checkTime e.happened) checkTime
  return out

/-- Основание из § 5, возникшее вследствие действий данного цедента. Факт
потери конкретной суммы и допустимость возражения в споре оцениваются отдельно. -/
def Case.objectionEvidence [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (g : Defences.Ground Key Party) (causedByAssignor : Bool) (proved : Moment) : Option (Evidence Key) := do
  let r ← c.book.rights.find? (fun r => r.claim.id == c.right)
  if g.right != c.right || g.debtor != r.claim.debtor || g.former != c.book.contract.assignor ||
      !g.established || !causedByAssignor then none
  else some ⟨c.deal,c.version,g.right,.objection g.id,g.arisen,proved⟩

end Obligations.ClaimTransfer.Warranty
