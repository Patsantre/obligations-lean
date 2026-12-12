import Obligations.ClaimTransferPayment

/-! Сарбаш, гл. 4, § 4, с. 219–221. После первой уступки может переходить
дальше весь оставшийся объём выделенного требования. У цедента первой
уступки сохраняется его самостоятельная доля из § 3. -/
namespace Obligations.ClaimTransfer
open Surety (Moment)
variable {Key Party Item : Type}

structure NextTransfer (Key Party : Type) where
  proposal : Proposal Key Party
  /-- Особые применимые условия этого перехода. По умолчанию исходные. -/
  terms : Option Terms := none
  deriving DecidableEq

structure Series (Key Party Item : Type) where
  base : File Key Party Item
  subsequent : List (NextTransfer Key Party) := []
  /-- При совпадающих отметках установленная пара «приобретение — распоряжение».
  Без такой связи два перехода требуют самостоятельного установления очерёдности. -/
  immediateLinks : List (Key × Key) := []

structure Stage (Key Party : Type) where
  proposal : Proposal Key Party
  finding : Finding
  quantity : Nat
  byIdentity : Nat

/-- Последнее известное должнику звено определяется его местом в цепочке
переходов. missing перечисляет недоказанные звенья до названного кредитора. -/
structure Advice (Key Party : Type) where
  notifiedPayee : Party
  lastDeal : Option Key := none
  missing : List Key := []
  mayAlsoPay : Option Party := none
  deriving DecidableEq

def Advice.mayAwaitProof (a : Advice Key Party) := !a.missing.isEmpty

/-- Оценка одного звена. Даты доставки уже сопоставлены с датой расчёта. -/
structure LinkReport (Key Party : Type) where
  deal : Key
  named : Party
  notified : Bool
  passed : Bool
  established : Bool
  reasonableTimeElapsed : Bool

structure Review (Key Party : Type) where
  advice : Advice Key Party
  unproved : List Key := []
  deriving DecidableEq

def Review.read (r : Review Key Party) (letter : LinkReport Key Party) : Review Key Party :=
  let gaps := if letter.passed && !letter.established then r.unproved ++ [letter.deal] else r.unproved
  let again := if !gaps.isEmpty && letter.reasonableTimeElapsed then some r.advice.notifiedPayee else none
  let advice := if letter.notified then ⟨letter.named,some letter.deal,gaps,again⟩ else r.advice
  ⟨advice,gaps⟩

/-- Любая история более ранних переходов даёт того же названного получателя,
если о последующем переходе уведомили. Это справедливо и тогда, когда
должник ещё вправе запросить доказательства. -/
theorem latestReportedPayee (start : Review Key Party) (earlier : List (LinkReport Key Party))
    (last : LinkReport Key Party) (noticed : last.notified = true) :
    ((earlier ++ [last]).foldl Review.read start).advice.notifiedPayee = last.named := by
  simp [List.foldl_append,Review.read,noticed]

private def Series.reports [DecidableEq Key] [DecidableEq Party] (chain : Series Key Party Item)
    (step : Stage Key Party) (cut : Moment) : Except Issue (List (LinkReport Key Party)) := do
  let p := step.proposal
  let f := chain.base
  let passed := step.finding.passes
  let letters := if passed then f.notices else f.notices.filter (fun n => n.sender = p.move.fromParty)
  let results ← if passed || step.finding.protectsAssignorNotice then noticeResults letters p cut f.proofs else pure [{}]
  let hasDocuments := f.proofs.any (·.supports p cut)
  return results.map (fun n => ⟨p.id,p.move.toParty,n.state != .absent,passed,n.state = .effective || hasDocuments,n.elapsed⟩)

/-- Для аннулированной сделки отдельное значение может сохранить письмо
управомоченного цедента (п. 20 Пленума № 54). Порядок stages — от раннего
перехода к позднему, независимо от порядка поступления писем. -/
def Series.possibleInstructions [DecidableEq Key] [DecidableEq Party] (chain : Series Key Party Item)
    (stages : List (Stage Key Party)) (cut : Moment) : Except Issue (List (Advice Key Party)) := do
  let initial : Review Key Party := {advice := {notifiedPayee := chain.base.claim.creditor}}
  let mut reviews := [initial]
  for step in stages do
    if cut.before step.proposal.move.effective then continue
    let reports ← chain.reports step cut
    reviews := (reviews.bind fun r => reports.map r.read).eraseDups
  return (reviews.map Review.advice).eraseDups

private def Advice.accepts [DecidableEq Party] (a : Advice Key Party) (who : Party) :=
  a.notifiedPayee == who || a.mayAlsoPay == some who

structure ChainState (Key Party : Type) (face : Nat) where
  account : Account Key Party face
  stages : List (Stage Key Party) := []
  /-- Предшествующие держатели, исполнение которым сохраняет силу
  из-за установленного обременения на соответствующем переходе. -/
  protectedFormer : List Party := []
  /-- Для поступления посреднику сохраняются фактический получатель и тот
  кредитор, за которого деньги получены. Последующая уступка остатка долга
  сама по себе не переносит отдельный долг посредника по этой проводке. -/
  collectionParties : List (Key × (Party × Party)) := []

def ChainState.collected [DecidableEq Key] [DecidableEq Party] (s : ChainState Key Party face)
    (collector beneficiary : Party) := s.account.atOld.foldl (fun total r =>
  if s.collectionParties.lookup r.1 = some (collector,beneficiary) then total+r.2.credited else total) (s.account.withAgent collector beneficiary)

def Series.applyMove [DecidableEq Key] [DecidableEq Party] (chain : Series Key Party Item)
    (s : ChainState Key Party chain.base.claim.quantity) (entry : NextTransfer Key Party) :
    Except Issue (ChainState Key Party chain.base.claim.quantity) := do
  let f := chain.base
  let p := entry.proposal
  let a := s.account
  if s.stages.isEmpty then
    let next ← f.move a
    let ended := next.byIdentity-a.byIdentity
    let granted := if next.finding.passes then next.holderBalance+ended else 0
    return {s with account := next,stages := [⟨p,next.finding,granted,ended⟩]}
  if let some parent := chain.immediateLinks.find? (·.2 == p.id) then
    if !s.stages.getLast?.any (fun last => last.proposal.id == parent.1 && last.finding.passes) then throw .notSuccessive
  if p.move.fromParty != a.holder || p.move.debtor != f.claim.debtor then throw .notSuccessive
  -- Предмет цепочки возник вследствие первого перехода.
  if !s.stages.any (fun x => x.finding.passes) then throw .notSuccessive
  let finding ← p.atTime {f.claim with creditor := a.holder,quantity := a.holderBalance}
    (entry.terms.getD f.terms) p.move.effective
  if !finding.passes then return {s with stages := s.stages ++ [⟨p,finding,0,0⟩]}
  let d ← (Division.mk a.holderBalance false).forDestination p.destination f.claim.monetary p.consented
  if d.assigned = 0 then return {s with stages := s.stages ++ [⟨p,.noShareTransferred,0,0⟩]}
  let account ← ({a with holder := p.move.toParty} : Account Key Party _).afterAcquisition f.claim.debtor
    (entry.terms.getD f.terms).onIdentity
  return {s with account,stages := s.stages ++ [⟨p,finding,d.assigned,account.byIdentity-a.byIdentity⟩]
                 protectedFormer := if d.mayPerformToOld then p.move.fromParty :: s.protectedFormer else s.protectedFormer}

def Series.movesThrough [DecidableEq Key] [DecidableEq Party] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (List (NextTransfer Key Party)) := do
  let f := chain.base
  if cut.before f.opening || !f.includesMove f.proposal.move.effective then throw .chronology
  if f.completeThrough.before cut then throw .incompleteHistory
  let mut rows := []
  let mut children := []
  let mut seen : List (Key × NextTransfer Key Party) := []
  for x in chain.subsequent do
    let p := x.proposal
    if p.move.right != f.claim.id || cut.before p.move.effective then continue
    if p.id = f.proposal.id then throw .conflict
    if p.move.effective.before f.proposal.move.effective then throw .chronology
    if let some prev := seen.lookup p.id then
      if prev != x then throw .conflict
      continue
    seen := (p.id,x) :: seen
    match (chain.immediateLinks.filter (·.2 == p.id)).eraseDups with
    | [(parent,_)] => children := (parent,x) :: children
    | [] =>
      if !f.proposal.move.effective.before p.move.effective then throw .chronology
      rows := ⟨p.move.right,p.id,p.move.effective,x⟩ :: rows
    | _ => throw .ambiguousOrder
  if cut.before f.proposal.move.effective then return []
  let roots ← rowsThrough f.claim.id f.opening cut rows
  let mut result := []
  for root in (NextTransfer.mk f.proposal none :: roots.map Entry.event) do
    let mut current := root
    result := current :: result
    for _ in [:children.length] do
      match children.filter (·.1 == current.proposal.id) with
      | [] => break
      | [(_,child)] =>
        if child.proposal.move.effective != current.proposal.move.effective then throw .chronology
        if child.proposal.move.fromParty != current.proposal.move.toParty then throw .notSuccessive
        result := child :: result
        current := child
      | _ => throw .ambiguousOrder
  if result.length != seen.length+1 then throw .chronology
  return result.reverse

def Series.post [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (s : ChainState Key Party chain.base.claim.quantity) (row : Entry Key (Posting Key Party Item)) :
    Except Issue (ChainState Key Party chain.base.claim.quantity) := do
  let f := chain.base
  let a := s.account
  let old := f.claim.creditor
  if row.event.selfPayment then throw .wrongReceipt
  if s.stages.length ≤ 1 then
    let next ← f.post a row
    let records := if (next.atOld.lookup row.id).isSome then (row.id,(old,f.proposal.move.toParty)) :: s.collectionParties
                   else s.collectionParties
    return {s with account := next,collectionParties := records}
  if let .protectedAtOther holder r units := row.event then return {s with account := ← f.creditProtected a holder r units}
  if let .paidForDebtor r := row.event then return {s with account := ← f.creditThird a r}
  if let .forward origin r := row.event then
    if let some lot := a.atAgents.lookup origin then
      return {s with account := ← a.forwardAgent origin lot f.claim.item r}
    let some (collector,beneficiary) := s.collectionParties.lookup origin | throw .unsupportedRemittance
    let some held := a.atOld.lookup origin | throw .unsupportedRemittance
    if collector != r.payer || r.item != f.claim.item then throw .wrongReceipt
    let already := if r.recipient = beneficiary then min r.quantity held.credited else 0
    let fresh := r.quantity-already
    if fresh > held.misdirected || (fresh>0 && r.recipient != a.holder) then throw .unsupportedRemittance
    return {s with account := a.forwardLot origin held r.recipient already fresh}
  let (r,allocation) ← match row.event with
    | .pay r => pure (r,none)
    | .payAllocated r n => pure (r,some n)
    | .forward .. | .paidForDebtor .. | .protectedAtOther .. => throw .wrongReceipt
  if r.payer != f.claim.debtor || r.item != f.claim.item then throw .wrongReceipt
  if allocation.any (· > r.quantity) then throw .paymentAllocation
  let guidance := chain.possibleInstructions s.stages row.time
  let special := (r.recipient = old && a.canStillPayOld) || s.protectedFormer.contains r.recipient || r.representsHolder
  let part ← match allocation with
    | some n => pure n
    | none => do
      if r.recipient != old || a.retained = 0 then pure 0
      else if a.holderBalance = 0 then pure r.quantity
      else
        let accepts ← if old == a.holder || special then pure true else consistentNotice ((← guidance).map (·.accepts old))
        if accepts && r.quantity ≥ a.remaining then pure a.retained
        else if !accepts && r.quantity ≤ a.retained then pure r.quantity
        else throw .paymentAllocation
  let b := if r.recipient = old then a.credit part true else {a with otherUnapplied := a.otherUnapplied+part}
  let paid := r.quantity-part
  if paid = 0 then return {s with account := b}
  if r.recipient = b.holder then return {s with account := (b.credit paid).recordReceipt r.recipient (min paid b.holderBalance)}
  if r.representsHolder && r.recipient != old &&
      !s.stages.any (fun x => x.finding.passes && x.proposal.move.fromParty == r.recipient) then
    return {s with account := b.collectForHolder row.id r.recipient paid}
  let inChain := r.recipient = old || s.stages.any (fun x => x.proposal.move.toParty = r.recipient)
  if !inChain && !special then return {s with account := {b with otherUnapplied := b.otherUnapplied+paid}}
  let protectedPayment ← if special then pure true else consistentNotice ((← guidance).map (·.accepts r.recipient))
  let updated := if protectedPayment then (b.credit paid).storeOld row.id {credited := min paid b.holderBalance}
                 else b.storeOld row.id {misdirected := paid,possibleAssigned := min paid b.holderBalance}
  return {s with account := updated,collectionParties := (row.id,(r.recipient,b.holder)) :: s.collectionParties}

/-- Одна выписка по основной сумме. Юридический момент перехода
предшествует оценке исполнения в этот же момент, как и в File.atTime. -/
def Series.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (ChainState Key Party chain.base.claim.quantity) := do
  let f := chain.base
  let mut moves ← chain.movesThrough cut
  let rows ← f.paymentRows cut
  let mut s : ChainState Key Party f.claim.quantity := {account := Account.opening f.claim}
  for row in rows do
    let (before,after) := moves.span (fun x => !row.time.before x.proposal.move.effective)
    for p in before do s ← chain.applyMove s p
    moves := after
    s ← chain.post s row
  for p in moves do s ← chain.applyMove s p
  return s

/-- Выписка по одной уступке без платежей до среза даёт тот же счёт,
что и применение сделки к исходному требованию. -/
theorem Series.single_account [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment)
    (single : chain.subsequent = []) (noCash : chain.base.paymentRows cut = .ok [])
    (opened : cut.before chain.base.opening = false)
    (included : chain.base.includesMove chain.base.proposal.move.effective = true)
    (complete : chain.base.completeThrough.before cut = false)
    (effective : cut.before chain.base.proposal.move.effective = false) :
    (chain.atTime cut).map ChainState.account = chain.base.move (Account.opening chain.base.claim) := by
  have moves : chain.movesThrough cut = .ok [⟨chain.base.proposal,none⟩] := by
    simp [Series.movesThrough,single,opened,included,complete,effective,rowsThrough,
      List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure]
    rfl
  cases run : chain.base.move (Account.opening chain.base.claim) <;>
    simp [Series.atTime,moves,noCash,Series.applyMove,run,List.isEmpty,List.forIn,List.forIn.loop,
      bind,Except.bind,pure,Except.pure,Except.map]

def Series.lastMoveState [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (ChainState Key Party chain.base.claim.quantity) := do
  let f := chain.base
  -- Для принадлежности на момент последнего перехода важны платежи до
  -- него. Оспариваемый позднейший платёж не препятствует оценке писем.
  let moves ← chain.movesThrough cut
  let some last := moves.getLast? | return {account := Account.opening f.claim}
  let stamp := last.proposal.move.effective
  let atMove := {chain with base := {f with payments := f.payments.filter (fun r => r.time.before stamp)}}
  atMove.atTime stamp

def Series.possibleAdviceAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (List (Advice Key Party)) := do
  chain.possibleInstructions (← chain.lastMoveState cut).stages cut

/-- Состоявшиеся переходы выделенной части в юридическом порядке. Более
поздняя оплата основной суммы сохраняет историю принадлежности права. -/
def Series.transfersAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (List (Stage Key Party)) := do
  return (← chain.lastMoveState cut).stages.filter (fun stage => stage.finding.passes)

def Series.adviceAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (Advice Key Party) := do
  match ← chain.possibleAdviceAt cut with
  | [one] => return one
  | _ => throw .noticeEvidence

def Series.claimsAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) (perform : Item → Nat → Act) :
    Except Issue (Option (Obligation Party Act) × Option (Obligation Party Act)) := do
  let s := (← chain.atTime cut).account
  let c := chain.base.claim
  return if s.finding.passes then (s.retainedClaim c perform,s.claim c perform) else (s.claim c perform,none)

/-- Та же история для модели независимой гарантии. Входом её прежней
процедуры служат только полные переходы основного требования. -/
def Series.mainHistory [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (cut : Moment) : Except Issue (IndependentGuarantee.Cession.MainHistory Key Party) := do
  let s ← chain.lastMoveState cut
  if s.account.splitAtTransfer then throw .partialTitle
  let steps := (s.stages.filter (fun x => x.finding.passes)).map Stage.proposal
  let immediate := (steps.zip (steps.drop 1)).filterMap fun (a,b) =>
    if chain.immediateLinks.contains (a.id,b.id) then some (a.move,b.move) else none
  return {moves := steps.map Proposal.move,completeThrough := some cut,immediate}

theorem seriesBalance (s : ChainState Key Party face) :
    s.account.retained + s.account.holderBalance + s.account.discharged = face :=
  bothSharesAccounted s.account

/-- Передача документа проверяется на основании состоявшегося перехода.
Платежи, поступившие после этого момента, не переписывают его объём. -/
def Series.stageFor [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (deal : Key) (cut : Moment) : Except Issue (Option (Stage Key Party)) := do
  let f := chain.base
  let candidates := (NextTransfer.mk f.proposal none :: chain.subsequent).filter (·.proposal.id == deal)
  let targets := candidates.filter (fun x => x.proposal.move.right = f.claim.id && !cut.before x.proposal.move.effective)
  if f.completeThrough.before cut then throw .incompleteHistory
  if cut.before f.opening then throw .chronology
  let some target := targets.head? | return none
  if targets.any (fun x => x != target) then throw .conflict
  let stamp := target.proposal.move.effective
  let before := {chain with base := {f with payments := f.payments.filter (fun r => r.time.before stamp)}}
  let s ← before.atTime stamp
  return s.stages.find? (fun x => x.proposal.id = deal)

end Obligations.ClaimTransfer
