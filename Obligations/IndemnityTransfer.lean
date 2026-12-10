import Obligations.Indemnity

namespace Obligations.Indemnity
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party : Type}

/-- Исходное требование о возмещении убытков принадлежит самой стороне
оговорки. Неправомерное действие должно причинить именно покрытую потерю. -/
structure ThirdPartyClaim (Key Party : Type) where
  indemnity : Damages.Ref Key Party
  original : Damages.Ref Key Party
  right : Key
  wrongfulAct : Evidence
  causedSameLoss : Evidence

private def Cash.forRight [DecidableEq Key] (x : Cash Key Party) (right : Key) : Except (Issue Key) Nat := do
  let .indemnity split := x.kind | return 0
  let some rows := split | throw .allocation
  if (rows.map Prod.fst).eraseDups.length != rows.length || rows.foldl (fun n p => n+p.2) 0 > x.amount then
    throw .allocation
  return (rows.lookup right).getD 0

/-- Если зачислено больше присуждённого, сумма перехода ограничивается
исполненной обязанностью. При разных назначениях одной излишней выплаты
требуется разнести излишек по отдельным операциям с установленным порядком. -/
private def Case.funding [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (right : Key) (when asOf : Moment) (rows : List (Cash Key Party)) : Except (Issue Key) Nat := do
  let payments := rows.filter (·.paid == when)
  if payments.isEmpty then return 0
  let prior := (rows.filter (fun p => p.paid.before when)).foldl (fun n p => n+p.amount) 0
  let available := (← c.awarded when asOf)-prior
  if available == 0 then return 0
  let gross := payments.foldl (fun n p => n+p.amount) 0
  let mut allocated := 0
  for x in payments do
    if x.amount > 0 then allocated := allocated+(← x.forRight right)
  if allocated == 0 then return 0
  if gross > available && allocated != gross then throw .allocation
  return min allocated available

/-- На каждом шаге общий журнал передаёт установленную часть реальной выплаты
модели перехода по закону (гл. 4). Для повторного транша входной остаток
берётся из предыдущей выписки. Чужие платежи, уведомления и возражения
после разделения разбираются по тому же праву, что при других переходах. -/
def Case.transfers [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (tort : ThirdPartyClaim Key Party) (lossFile : Damages.File Key Party) (breach : Option (Damages.Breach Key Party))
    (first : ClaimTransfer.File Key Party Key) (later : List (ClaimTransfer.File Key Party Key))
    (cut asOf : Moment) : Except (Issue Key) (List (ClaimTransfer.Statutory.Case Key Party Key)) := do
  let r := c.event.ref
  if tort.indemnity != r || lossFile.ref != tort.original || lossFile.ref.creditor != r.creditor ||
      lossFile.ref.debtor == r.debtor || lossFile.ref.debtor == r.creditor ||
      lossFile.market.currency != c.clause.currency || cut.before first.opening || asOf.before cut then throw .scope
  let initial ← (lossFile.award breach first.opening asOf Prod.mk).mapError Issue.valuation
  if first.claim.quantity != initial.damages || first.opensBeforeEntries then throw .scope
  let wrong := tort.wrongfulAct.atTime asOf
  let causal := tort.causedSameLoss.atTime asOf
  let cash ← if first.claim.quantity == 0 || wrong == some false || causal == some false then pure []
    else c.entries cut asOf (fun k => k matches .indemnity _)
  let fundingAt := fun stamp => do
    let funds ← c.funding tort.right stamp asOf cash
    if funds > 0 && (wrong.isNone || causal.isNone) then throw Issue.allocation
    return funds
  let mut history : List (ClaimTransfer.Statutory.Case Key Party Key) := []
  let mut seen : List Moment := []
  let mut ids : List Key := []
  let mut posted : List Key := []
  for f in first :: later do
    let p := f.proposal
    let m := p.move
    if m.right != tort.right || f.claim.id != tort.right || !f.claim.monetary || f.claim.item != c.clause.currency ||
        m.debtor != tort.original.debtor || f.claim.debtor != m.debtor || m.fromParty != r.creditor ||
        f.claim.creditor != m.fromParty || m.toParty != r.debtor || ids.contains p.id then throw .scope
    -- Первая выписка также позволяет запросить состояние до первой выплаты.
    if !history.isEmpty && cut.before m.effective then continue
    let mut ledger := f
    if let old :: _ := history then
      if f.opensBeforeEntries then throw .chronology
      let next ← (old.nextOnRetained f.opening asOf p (.performance (.indemnity false) r.duty)).mapError Issue.transfer
      -- После открытия новой выписки дальнейшие платежи на оставшуюся
      -- у потерпевшего часть должны проводиться уже в ней.
      let atEnd ← (old.retainedAt cut asOf).mapError Issue.transfer
      if atEnd.quantity != next.ledger.claim.quantity then throw .allocation
      ledger := {f with claim := next.ledger.claim,terms := next.ledger.terms,scope := old.ledger.scope}
    if ledger.completeThrough.before cut then throw .incomplete
    let mut amount := 0
    if !cut.before m.effective then
      let available ← (ClaimTransfer.Statutory.priorPrincipal ledger).mapError Issue.transfer
      if available > 0 then amount ← fundingAt m.effective
    let credit : ClaimTransfer.Statutory.Credit Key Party Key :=
      ⟨p.id,p.id,m.right,r.duty,r.debtor,r.creditor,c.clause.currency,m.effective,amount,some amount⟩
    let rs : ClaimTransfer.Statutory.Receipts Key Party Key := ⟨[credit],some cut,some asOf⟩
    let basis := ClaimTransfer.Statutory.Basis.performance (.indemnity (amount > 0)) r.duty
    let ops ← (ledger.paymentRows cut).mapError (fun e => Issue.transfer (.account e))
    for op in ops do
      if posted.contains op.id then throw (.conflict op.id)
      posted := op.id :: posted
    history := ⟨{ledger with completeThrough := cut},basis,rs,[]⟩ :: history
    seen := m.effective :: seen
    ids := p.id :: ids
  for stamp in (cash.map (·.paid)).eraseDups do
    if seen.contains stamp then continue
    -- Если к выплате у потерпевшего уже ничего не осталось, разносить её
    -- на исчерпанное требование и создавать пустую выписку не требуется.
    let active := history.find? (fun b => !stamp.before b.ledger.proposal.move.effective)
    if let some b := active.orElse (fun _ => history.getLast?) then
      if !stamp.before b.ledger.opening then
        let prior := {b with ledger := {b.ledger with payments := b.ledger.payments.filter (fun x => x.time.before stamp)}}
        let held ← (prior.retainedAt stamp asOf).mapError Issue.transfer
        if held.quantity == 0 then continue
    if (← fundingAt stamp) > 0 then throw .allocation
  if let last :: rest := history then
    -- Даже получившаяся выписка с нулевой суммой проверяет порядок её открытия.
    let _ ← (last.atTime cut asOf).mapError Issue.transfer
    return (last :: rest).reverse
  throw .scope

structure Title (originalAmount : Nat) where
  victim : Nat
  indemnifier : Nat
  discharged : Nat
  balanced : victim + indemnifier + discharged = originalAmount
  deriving DecidableEq

/-- Совокупный остаток права против третьего лица. Всякая перешедшая часть
учитывается один раз, остаток потерпевшего читается по последней выписке. -/
def Case.title [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (tort : ThirdPartyClaim Key Party) (lossFile : Damages.File Key Party) (breach : Option (Damages.Breach Key Party))
    (first : ClaimTransfer.File Key Party Key) (later : List (ClaimTransfer.File Key Party Key))
    (cut asOf : Moment) : Except (Issue Key) (Title first.claim.quantity) := do
  let branches ← c.transfers tort lossFile breach first later cut asOf
  let mut victim := first.claim.quantity
  let mut indemnifier := 0
  for b in branches do
    let s ← (b.atTime cut asOf).mapError Issue.transfer
    if s.finding.passes then
      indemnifier := indemnifier+s.holderBalance
      victim := s.retained
    else victim := s.remaining
  if h : victim+indemnifier ≤ first.claim.quantity then
    return ⟨victim,indemnifier,first.claim.quantity-(victim+indemnifier),by omega⟩
  throw .allocation

end Obligations.Indemnity
