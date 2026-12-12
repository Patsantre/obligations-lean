import Obligations.ClaimScope

namespace Obligations.ClaimTransfer
open Surety (Moment)
variable {Key Party Item Act E : Type} {originalAmount : Nat}

structure Entry (Key E : Type) where
  right : Key
  id : Key
  time : Moment
  event : E
  deriving DecidableEq

private def insertRow (r : Entry Key E) : List (Entry Key E) → List (Entry Key E)
  | [] => [r]
  | x :: xs => if r.time.before x.time then r :: x :: xs else x :: insertRow r xs

/-- Начальный остаток установлен на конец opening. Совпавшие копии одной
операции встречаются в нескольких выписках. У самостоятельных операций
с одним временем должен быть установлен порядок. -/
def rowsThrough [DecidableEq Key] [DecidableEq E] (right : Key) (opening cut : Moment)
    (rows : List (Entry Key E)) (includeOpening := false) : Except Issue (List (Entry Key E)) := do
  let mut result : List (Entry Key E) := []
  for r in rows do
    if r.right = right && !cut.before r.time && (opening.before r.time || (includeOpening && opening == r.time)) then
      if let some seen := result.find? (fun x => x.id = r.id) then
        if seen != r then throw .conflict
      else
        if result.any (fun x => x.time = r.time) then throw .ambiguousOrder
        result := insertRow r result
  return result

structure Payment (Party Item : Type) where
  payer : Party
  recipient : Party
  item : Item
  quantity : Nat
  /-- Установлено полномочие получателя принять именно это исполнение. -/
  representsHolder : Bool := false
  deriving DecidableEq

inductive Posting (Key Party Item : Type) where
  | pay (received : Payment Party Item)
  /-- Исполнение иному лицу погашает установленную часть долга в силу защиты
  должника. Деньги не поступали держателю и не учитываются как его выручка. -/
  | protectedAtOther (holder : Party) (received : Payment Party Item) (protectedUnits : Nat)
  /-- Надлежащий кредитор уже принял эту чистую часть основного долга
  от третьего лица, чьи отношения с должником определяет другое основание. -/
  | paidForDebtor (received : Payment Party Item)
  /-- Из одного принятого платежа указанная сумма предназначена оставшемуся
  у цедента требованию, остальное — уступленной части. -/
  | payAllocated (received : Payment Party Item) (forRetained : Nat)
  | forward (original : Key) (received : Payment Party Item)
  deriving DecidableEq

def Posting.selfPayment [DecidableEq Party] : Posting Key Party Item → Bool
  | .pay r | .payAllocated r _ | .paidForDebtor r | .protectedAtOther _ r _ | .forward _ r =>
    r.quantity > 0 && r.payer == r.recipient

inductive StatutoryTurnover where | unexamined | applies | excluded | specialRule | conflict deriving DecidableEq

/-- Договорный размер передачи из одного поступления. Дробная доля
с округлением вниз применяется лишь когда так договорились стороны. -/
inductive CollectionRule where
  | all | retain | deduct (units : Nat)
  | fraction (numerator denominator : Nat) (positive : 0 < denominator) (within : numerator ≤ denominator)

def CollectionRule.share (rule : CollectionRule) (amount : Nat) := match rule with
  | .all => amount | .retain => 0 | .deduct n => amount-n | .fraction n d _ _ => amount*n/d

structure File (Key Party Item : Type) where
  claim : Claim Key Party Item
  opening : Moment
  completeThrough : Moment
  proposal : Proposal Key Party
  terms : Terms := {}
  notices : List (Notice Key Party) := []
  payments : List (Entry Key (Posting Key Party Item)) := []
  scope : Scope := {}
  proofs : List (TransferProof Key Party) := []
  statutoryTurnover : StatutoryTurnover := .unexamined
  collectionRule : CollectionRule := .all
  /-- Остаток дан на начало opening, до перехода права и проводок с той же
  отметкой. По умолчанию выписка начинается после всех операций в opening. -/
  opensBeforeEntries : Bool := false

def File.includesMove (f : File Key Party Item) (stamp : Moment) :=
  f.opening.before stamp || (f.opensBeforeEntries && f.opening == stamp)

def File.paymentRows [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (cut : Moment) :=
  rowsThrough f.claim.id f.opening cut f.payments f.opensBeforeEntries

inductive OpeningIssue where
  | security (why : SecurityPayment.Issue) | missingDebt
  deriving DecidableEq

/-- Продолжение выписки по обеспечительному платежу после последней уже
учтённой операции. Переносится только остаток названного требования. -/
def File.fromSecurity [DecidableEq Key] [DecidableEq Party] (source : SecurityPayment.File Key Party)
    (opening through : Moment) (p : Proposal Key Party) (character : Character) :
    Except OpeningIssue (File Key Party (SecurityPayment.Asset Key)) := do
  let s ← (source.atTime opening).mapError OpeningIssue.security
  let some debt := s.debts.lookup p.move.right | throw .missingDebt
  return {claim := Claim.ofAccount debt character,opening,completeThrough := through,proposal := p}

structure AtOld where
  /-- Уже погасило основной долг, но ещё остаётся у цедента. -/
  credited : Nat := 0
  /-- Передано неуправомоченному прежнему кредитору после уведомления. -/
  misdirected : Nat := 0
  handedFromCredited : Nat := 0
  handedFromMisdirected : Nat := 0
  /-- Верхняя граница суммы из ошибочного поступления, относимой к
  уступленной части на дату получения. Принадлежность устанавливается отдельно. -/
  possibleAssigned : Nat := 0
  deriving DecidableEq

def AtOld.forwarded (lot : AtOld) := lot.handedFromCredited+lot.handedFromMisdirected

def AtOld.handOver (lot : AtOld) (fromCredited fromMisdirected : Nat) : AtOld :=
  {lot with credited := lot.credited-fromCredited,misdirected := lot.misdirected-fromMisdirected,
            handedFromCredited := lot.handedFromCredited+fromCredited,
            handedFromMisdirected := lot.handedFromMisdirected+fromMisdirected}

def AtOld.owed (lot : AtOld) (rule : CollectionRule) (establishedFromMisdirected : Nat) :=
  rule.share (lot.credited+lot.handedFromCredited+establishedFromMisdirected) - lot.forwarded

/-- Остаток конкретного платежа, принятого представителем за кредитора. -/
structure AgentReceipt (Party : Type) where
  agent : Party
  beneficiary : Party
  held : Nat

structure Account (Key Party : Type) (originalAmount : Nat) where
  holder : Party
  remaining : Nat
  discharged : Nat := 0
  atOld : List (Key × AtOld) := []
  otherUnapplied : Nat := 0
  finding : Finding := .beforeTransfer
  balanced : remaining + discharged = originalAmount
  /-- Остаток требования, оставленного цеденту при частичной уступке. -/
  retained : Nat := 0
  withinRemaining : retained ≤ remaining
  canStillPayOld : Bool := false
  splitAtTransfer : Bool := false
  /-- Остаток части, названной в письме цедента, при несостоявшемся переходе.
  Границы могут различаться после платежа без указания части. -/
  notifiedPortion : Except Issue (Nat × Nat) := .ok (0,0)
  /-- Только фактически полученное этим лицом как цессионарием в счёт
  уступленной части, включая перечисленное ему прежним кредитором. -/
  assigneeReceipts : List (Party × Nat) := []
  /-- Часть погашения, возникшая по ст. 413 без предоставления должника. -/
  byIdentity : Nat := 0
  identityWithin : byIdentity ≤ discharged := by decide
  atAgents : List (Key × AgentReceipt Party) := []

def Account.opening (c : Claim Key Party Item) : Account Key Party c.quantity :=
  {holder := c.creditor,remaining := c.quantity,discharged := 0,retained := 0,balanced := rfl,withinRemaining := Nat.zero_le _}

/-- Указанный в holder кредитор имеет весь остаток до уступки и свою долю после неё. -/
def Account.holderBalance (s : Account Key Party originalAmount) := s.remaining-s.retained

def Account.credit (s : Account Key Party originalAmount) (amount : Nat) (forRetained := false) : Account Key Party originalAmount :=
  let part := min (if forRetained then s.retained else s.holderBalance) amount
  {s with remaining := s.remaining-part,discharged := s.discharged+part,
          retained := if forRetained then s.retained-part else s.retained
          otherUnapplied := s.otherUnapplied+(amount-part)
          balanced := by have h := s.balanced; have b := s.withinRemaining
                         cases forRetained <;> simp [part,Account.holderBalance] <;> omega
          identityWithin := Nat.le_trans s.identityWithin (Nat.le_add_right ..)
          withinRemaining := by have b := s.withinRemaining
                                cases forRetained <;> simp [part,Account.holderBalance] <;> omega}

def Account.byPerformance (s : Account Key Party originalAmount) := s.discharged-s.byIdentity

theorem Account.methodsAccounted (s : Account Key Party originalAmount) :
    s.remaining + s.byPerformance + s.byIdentity = originalAmount := by
  have h := s.identityWithin
  have b := s.balanced
  unfold Account.byPerformance
  omega

/-- Титул уже перешёл. При обычном совпадении прекращается только
оказавшаяся у должника доля. Остаток цедента и денежные поступления
сохраняются. -/
def Account.afterAcquisition [DecidableEq Party] (s : Account Key Party originalAmount)
    (debtor : Party) (rule : IdentityRule) : Except Issue (Account Key Party originalAmount) := do
  if s.holder != debtor || s.holderBalance == 0 then return s
  match rule with
  | .byStatute _ | .byNature _ => return s
  | .unresolved => throw .merger
  | .ordinary =>
    let n := s.holderBalance
    return {s with
      remaining := s.retained,discharged := s.discharged+n,byIdentity := s.byIdentity+n,
      withinRemaining := Nat.le_refl _,identityWithin := Nat.add_le_add_right s.identityWithin n,
      balanced := by have h := s.withinRemaining; have b := s.balanced; simp only [n,Account.holderBalance]; omega}

theorem coincidenceKeepsRetainedAndPayments [DecidableEq Party] (s : Account Key Party originalAmount) :
    (s.afterAcquisition s.holder .ordinary).map (fun a => (a.remaining,a.byPerformance,a.assigneeReceipts)) =
      .ok (s.retained,s.byPerformance,s.assigneeReceipts) := by
  have inside := s.withinRemaining
  have identity := s.identityWithin
  simp [Account.afterAcquisition,Account.holderBalance,Account.byPerformance]
  split <;> simp_all [Except.map,pure,Except.pure] <;> omega

theorem creditPreservesBalance (s : Account Key Party originalAmount) (amount : Nat) :
    (s.credit amount).remaining + (s.credit amount).discharged = s.remaining + s.discharged := by
  rw [(s.credit amount).balanced,s.balanced]

theorem retainedPaymentKeepsOtherShare (s : Account Key Party originalAmount) (amount : Nat) :
    (s.credit amount true).holderBalance = s.holderBalance := by
  have h := s.withinRemaining
  simp [Account.credit,Account.holderBalance]
  omega

theorem assigneePaymentKeepsRetained (s : Account Key Party originalAmount) (amount : Nat) :
    (s.credit amount).retained = s.retained := rfl

def Account.storeOld [DecidableEq Key] (s : Account Key Party originalAmount) (id : Key) (a : AtOld) : Account Key Party originalAmount :=
  {s with atOld := (id,a) :: s.atOld.filter (fun x => x.1 != id)}

def Account.receivedBy [DecidableEq Party] (s : Account Key Party originalAmount) (who : Party) : Nat :=
  (s.assigneeReceipts.lookup who).getD 0

def Account.recordReceipt [DecidableEq Party] (s : Account Key Party originalAmount) (who : Party) (units : Nat) :=
  if units = 0 then s else
    {s with assigneeReceipts := (who,s.receivedBy who+units) :: s.assigneeReceipts.filter (fun x => x.1 != who)}

/-- Пересылка уже зачтённой суммы меняет только взаиморасчёт кредиторов.
Основной долг уменьшается на впервые дошедшую до держателя часть. -/
def Account.forwardLot [DecidableEq Key] [DecidableEq Party] (s : Account Key Party originalAmount)
    (id : Key) (lot : AtOld) (recipient : Party) (already fresh : Nat) :=
  let next := (s.credit fresh).storeOld id (lot.handOver already fresh)
  next.recordReceipt recipient (already+min fresh s.holderBalance)

theorem remainingAfterForward [DecidableEq Key] [DecidableEq Party] (s : Account Key Party originalAmount)
    (id : Key) (lot : AtOld) (recipient : Party) (already fresh : Nat) :
    (s.forwardLot id lot recipient already fresh).remaining = s.remaining-min fresh s.holderBalance := by
  unfold Account.forwardLot Account.recordReceipt
  split <;> simp [Account.storeOld,Account.credit,Nat.min_comm]

theorem AtOld.owedAfterHandover (lot : AtOld) (rule : CollectionRule) (qualified paid fresh : Nat)
    (within : paid ≤ lot.credited) :
    (lot.handOver paid fresh).owed rule qualified = lot.owed rule qualified-(paid+fresh) := by
  have h : lot.credited-paid+(lot.handedFromCredited+paid) = lot.credited+lot.handedFromCredited := by omega
  simp only [AtOld.owed,AtOld.handOver,AtOld.forwarded,h]
  omega

private def Account.payOriginal (s : Account Key Party originalAmount) (amount : Nat)
    (forRetained : Option Nat := none) : Account Key Party originalAmount :=
  let next := s.credit amount
  if !s.finding.protectsAssignorNotice then next else
    let applied := s.remaining-next.remaining
    {next with notifiedPortion := s.notifiedPortion.map fun (lo,hi) =>
      match forRetained with
      | some own => let assigned := amount-own
                    (min next.remaining (lo-assigned),min next.remaining (hi-assigned))
      | none => (lo-applied,min hi next.remaining)}

private def Account.payNamed (s : Account Key Party originalAmount) (amount : Nat)
    (forRetained : Option Nat) : Except Issue (Account Key Party originalAmount) := do
  let (lo,hi) ← s.notifiedPortion
  let offered := amount-forRetained.getD 0
  let credited := min offered lo
  if credited != min offered hi then throw .paymentAllocation
  let next := s.credit credited
  return {next with otherUnapplied := next.otherUnapplied+(amount-credited),
                    notifiedPortion := .ok (lo-credited,hi-credited)}

def Account.collectForHolder (s : Account Key Party originalAmount) (id : Key) (agent : Party) (amount : Nat) :=
  let credited := min amount s.holderBalance
  let next := s.credit credited
  if credited == 0 then next else
    {next with atAgents := (id, ⟨agent, s.holder, credited⟩) :: s.atAgents}

def Account.withAgent [DecidableEq Party] (s : Account Key Party originalAmount) (agent beneficiary : Party) :=
  s.atAgents.foldl (fun total (_, r) =>
    if r.agent == agent && r.beneficiary == beneficiary then total + r.held else total) 0

/-- Перечисление представителем уменьшает только остаток у него и отмечает
фактическое получение денег кредитором. Должнику платёж уже зачтён. -/
def Account.forwardAgent [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (s : Account Key Party originalAmount) (origin : Key) (lot : AgentReceipt Party)
    (item : Item) (r : Payment Party Item) : Except Issue (Account Key Party originalAmount) := do
  if r.item != item || r.payer != lot.agent || r.recipient != lot.beneficiary then throw .wrongReceipt
  if r.quantity > lot.held then throw .unsupportedRemittance
  let updated := {lot with held := lot.held - r.quantity}
  let next := {s with atAgents := (origin, updated) :: s.atAgents.filter (fun row => row.1 != origin)}
  return next.recordReceipt r.recipient r.quantity

def File.payHolder [DecidableEq Key] [DecidableEq Party] (f : File Key Party Item)
    (s : Account Key Party f.claim.quantity) (id : Key) (atTime : Moment) (r : Payment Party Item)
    (forRetained : Option Nat := none) : Except Issue (Account Key Party f.claim.quantity) := do
  if r.quantity = 0 then return s
  let p := f.proposal
  let c := f.claim
  let newHolder := p.move.toParty
  let oldAfter := s.finding.passes && r.recipient = c.creditor
  if r.recipient = s.holder then
    let next := s.payOriginal r.quantity forRetained
    return if s.finding.passes then next.recordReceipt r.recipient (s.remaining-next.remaining) else next
  if r.representsHolder && s.finding.passes && !oldAfter then return s.collectForHolder id r.recipient r.quantity
  if r.representsHolder || (oldAfter && s.canStillPayOld) then
    let next := s.payOriginal r.quantity forRetained
    return if oldAfter then next.storeOld id {credited := min s.holderBalance r.quantity} else next
  if oldAfter then
    let results ← noticeResults f.notices p atTime f.proofs
    if ← consistentNotice (results.map fun n => n.state = .absent || n.state = .oldAgain) then
      return (s.credit r.quantity).storeOld id {credited := min s.holderBalance r.quantity}
    return s.storeOld id {misdirected := r.quantity,possibleAssigned := min s.holderBalance r.quantity}
  -- П. 20 Пленума № 54: сообщение самого цедента может защитить
  -- заплатившего указанному лицу и при недействительности сделки.
  if r.recipient = newHolder && s.finding.protectsAssignorNotice then
    let fromOld := f.notices.filter fun n => n.sender = c.creditor
    let n ← noticeAt fromOld p atTime
    if s.remaining = 0 then return {s with otherUnapplied := s.otherUnapplied+r.quantity}
    if n = .uncertain then
      let hypothetical ← s.payNamed r.quantity forRetained
      if hypothetical.remaining = s.remaining then return hypothetical
      throw .noticeEvidence
    if n = .effective then return ← s.payNamed r.quantity forRetained
  return {s with otherUnapplied := s.otherUnapplied+r.quantity}

def File.pay [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (s : Account Key Party f.claim.quantity) (id : Key) (atTime : Moment) (r : Payment Party Item)
    (allocation : Option Nat) : Except Issue (Account Key Party f.claim.quantity) := do
  if r.payer != f.claim.debtor || r.item != f.claim.item then throw .wrongReceipt
  if allocation.any (· > r.quantity) then throw .paymentAllocation
  if !s.finding.passes then return ← f.payHolder s id atTime r allocation
  let forOld ← match allocation with
    | some n => pure n
    | none => do
      if r.recipient != f.claim.creditor || s.retained = 0 then pure 0
      else if s.holderBalance = 0 then pure r.quantity
      else
        let informed ← noticeAt f.notices f.proposal atTime f.proofs
        let protectedOld := s.canStillPayOld || r.representsHolder || informed = .absent || informed = .oldAgain
        if protectedOld && r.quantity ≥ s.remaining then pure s.retained
        else if !protectedOld && (informed = .effective || informed = .waitingForProof) && r.quantity ≤ s.retained then pure r.quantity
        else throw .paymentAllocation
  let st := if r.recipient = f.claim.creditor then s.credit forOld true
            else {s with otherUnapplied := s.otherUnapplied+forOld}
  return ← f.payHolder st id atTime {r with quantity := r.quantity-forOld}

def File.creditThird [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (s : Account Key Party f.claim.quantity) (r : Payment Party Item) : Except Issue (Account Key Party f.claim.quantity) := do
  if r.item != f.claim.item || r.payer = f.claim.debtor || r.payer = r.recipient then throw .wrongReceipt
  if r.recipient = s.holder && r.quantity ≤ s.holderBalance then
    let next := s.payOriginal r.quantity
    return if s.finding.passes then next.recordReceipt r.recipient r.quantity else next
  if r.recipient = f.claim.creditor && r.quantity ≤ s.retained then return s.credit r.quantity true
  throw .wrongReceipt

def File.creditProtected [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (s : Account Key Party f.claim.quantity) (holder : Party) (r : Payment Party Item) (units : Nat) :
    Except Issue (Account Key Party f.claim.quantity) := do
  if holder != s.holder || r.recipient == holder || r.recipient == f.claim.creditor ||
      r.payer != f.claim.debtor || r.item != f.claim.item || units > r.quantity then throw .wrongReceipt
  let next := s.payOriginal units
  return {next with otherUnapplied := next.otherUnapplied+(r.quantity-units)}

def File.post [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (s : Account Key Party f.claim.quantity) (row : Entry Key (Posting Key Party Item)) :
    Except Issue (Account Key Party f.claim.quantity) := do
  let p := f.proposal
  let c := f.claim
  let newHolder := p.move.toParty
  if row.event.selfPayment then throw .wrongReceipt
  match row.event with
  | .protectedAtOther holder r units => f.creditProtected s holder r units
  | .paidForDebtor r => f.creditThird s r
  | .forward original r =>
    if let some lot := s.atAgents.lookup original then
      return ← s.forwardAgent original lot c.item r
    if !s.finding.passes || r.payer != c.creditor || r.recipient != newHolder || r.item != c.item then throw .wrongReceipt
    let some a := s.atOld.lookup original | throw .unsupportedRemittance
    if r.quantity > a.credited+a.misdirected then throw .unsupportedRemittance
    let already := min a.credited r.quantity
    let fresh := r.quantity-already
    return s.forwardLot original a r.recipient already fresh
  | .pay r => f.pay s row.id row.time r none
  | .payAllocated r n => f.pay s row.id row.time r (some n)

/-- В состоявшейся уступке должник платит надлежащему кредитору
с прямым указанием его доли. Поступление цессионарию учитывается ещё
и в отношениях кредиторов, не уменьшая основной долг второй раз. -/
theorem File.postDesignated [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (s : Account Key Party f.claim.quantity) (id : Key) (t : Moment)
    (cash : Nat) (side : Bool) (passed : s.finding = .passed)
    (holders : s.holder ≠ f.claim.creditor) (newParty : f.claim.debtor ≠ s.holder)
    (oldParty : f.claim.debtor ≠ f.claim.creditor) :
    let who := if side then f.claim.creditor else s.holder
    let row : Entry Key (Posting Key Party Item) := ⟨f.claim.id,id,t,
      .payAllocated ⟨f.claim.debtor,who,f.claim.item,cash,false⟩ (if side then cash else 0)⟩
    let balances := fun (a : Account Key Party f.claim.quantity) =>
      (a.holder,a.remaining,a.retained,a.discharged,a.otherUnapplied)
    (f.post s row).map balances = .ok (balances (s.credit cash side)) := by
  by_cases credited : s.remaining - (s.remaining - min (s.remaining - s.retained) cash) = 0 <;>
    cases side <;> by_cases zero : cash = 0 <;>
    simp [File.post,Posting.selfPayment,File.pay,File.payHolder,Account.payOriginal,Account.recordReceipt,
      Account.credit,Account.holderBalance,holders,newParty,oldParty,passed,Finding.passes,
      Finding.protectsAssignorNotice,zero,credited,Nat.not_lt_zero,Option.any,Except.map,pure,Except.pure,bind,Except.bind] <;>
    (try split) <;> simp_all [Account.holderBalance]

private theorem Account.credit_zero (s : Account Key Party originalAmount) (side : Bool) :
    s.credit 0 side = s := by cases s; cases side <;> simp [Account.credit]

/-- Платёж прежнему кредитору, целиком назначенный на уступленную часть.
По результатам уведомления проводка либо погашает долг, либо сохраняет
ошибочное поступление для отдельного учёта. -/
theorem File.postFormer [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (s : Account Key Party f.claim.quantity) (id : Key) (t : Moment)
    (cash : Nat) (positive : cash ≠ 0) (passed : s.finding = .passed)
    (different : f.claim.creditor ≠ s.holder) (parties : f.claim.debtor ≠ f.claim.creditor)
    (ordinary : s.canStillPayOld = false) :
    let row : Entry Key (Posting Key Party Item) := ⟨f.claim.id,id,t,
      .payAllocated ⟨f.claim.debtor,f.claim.creditor,f.claim.item,cash,false⟩ 0⟩
    f.post s row = (do
      let reports ← noticeResults f.notices f.proposal t f.proofs
      let protectedOld ← consistentNotice (reports.map fun n => n.state = .absent || n.state = .oldAgain)
      if protectedOld then
        return (s.credit cash).storeOld id {credited := min s.holderBalance cash}
      else return s.storeOld id {misdirected := cash,possibleAssigned := min s.holderBalance cash}) := by
  simp [File.post,Posting.selfPayment,File.pay,File.payHolder,positive,passed,Finding.passes,
    different,parties,ordinary,Account.credit_zero,Option.any,Nat.not_lt_zero,bind,Except.bind,pure,Except.pure]
  repeat' split <;> simp_all

def File.move [DecidableEq Key] [DecidableEq Party] (f : File Key Party Item)
    (s : Account Key Party f.claim.quantity) : Except Issue (Account Key Party f.claim.quantity) := do
  let terms := if f.scope.partialAssignmentRestricted &&
      (f.scope.principal.resolve s.remaining).toOption.any (fun n => 0 < n && n < s.remaining)
    then {f.terms with contractualRestriction := true} else f.terms
  let found ← f.proposal.atTime {f.claim with quantity := s.remaining} terms f.proposal.move.effective
  if !found.passes then
    let portion := if found.protectsAssignorNotice then (f.scope.principal.resolve s.remaining).map (fun n => (n,n))
                   else .ok (0,0)
    return {s with finding := found,notifiedPortion := portion}
  let division ← f.scope.divide s.remaining f.claim.monetary f.proposal.consented
  let division ← division.forDestination f.proposal.destination f.claim.monetary f.proposal.consented
  if division.assigned = 0 then return {s with finding := .noShareTransferred}
  let acquired := {s with
                 holder := f.proposal.move.toParty,retained := s.remaining-division.assigned,
                 withinRemaining := Nat.sub_le _ _,canStillPayOld := division.mayPerformToOld,
                 splitAtTransfer := division.assigned < s.remaining,finding := found}
  acquired.afterAcquisition f.claim.debtor terms.onIdentity

def File.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (cut : Moment) : Except Issue (Account Key Party f.claim.quantity) := do
  if cut.before f.opening || !f.includesMove f.proposal.move.effective then throw .chronology
  if f.completeThrough.before cut then throw .incompleteHistory
  let rows ← f.paymentRows cut
  let mut s := Account.opening f.claim
  for r in rows do
    if s.finding = .beforeTransfer && !r.time.before f.proposal.move.effective then s ← f.move s
    s ← f.post s r
  if s.finding = .beforeTransfer && !cut.before f.proposal.move.effective then s ← f.move s
  return s

/-- При споре о титуле из-за обременительности полное исполнение цеденту
может прекращать долг при обоих возможных исходах. Выводим только общий
остаток и погашенную сумму, если они действительно совпали. -/
def File.principalTotals [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item) (cut : Moment) :
    Except Issue (Nat × Nat) := do
  let totals := fun (s : Account Key Party f.claim.quantity) => (s.remaining,s.discharged)
  match f.atTime cut with
  | .ok s => return totals s
  | .error .burdensomeTitle =>
    let resolve := fun (title : BurdenTitle) =>
      let change : DestinationChange := if f.proposal.destination = .substantial .unresolved then .substantial title else f.proposal.destination
      {f with proposal := {f.proposal with destination := change},
              scope := {f.scope with burdenTitle := if f.scope.burdenTitle = BurdenTitle.unresolved then title else f.scope.burdenTitle}}
    let passed := resolve .passed
    let stayed := resolve .stayed
    let a ← passed.atTime cut
    let b ← stayed.atTime cut
    if totals a = totals b then return totals a else throw .burdensomeTitle
  | .error issue => throw issue

def Account.claim [DecidableEq Party] (s : Account Key Party originalAmount) (c : Claim Key Party Item) (perform : Item → Nat → Act) :=
  if s.holder == c.debtor then none else c.duty s.holder s.holderBalance perform

def Account.retainedClaim (s : Account Key Party originalAmount) (c : Claim Key Party Item) (perform : Item → Nat → Act) :=
  c.duty c.creditor s.retained perform

theorem bothSharesAccounted (s : Account Key Party originalAmount) :
    s.retained + s.holderBalance + s.discharged = originalAmount := by
  have h := s.balanced
  have b := s.withinRemaining
  unfold Account.holderBalance
  omega

def Account.toForward (s : Account Key Party originalAmount) := s.atOld.foldl (fun total x => total+x.2.credited) 0
def Account.misdirected (s : Account Key Party originalAmount) := s.atOld.foldl (fun total x => total+x.2.misdirected) 0

/-- Выписка подтверждает сбор средств цедентом. Для договорной уступки в
расчёт включена бесспорная часть. Назначение ошибочного платежа учитывает Bargain.Book.forwardDuty. -/
def Account.forwardDuty (s : Account Key Party originalAmount) (f : File Key Party Item) (perform : Item → Nat → Act) :=
  let ordinary : Bool := match f.proposal.route with
    | .agreement .. => true
    | .byLaw _ true => f.statutoryTurnover == .applies
    | _ => false
  let confirmed := s.atOld.foldl (fun n entry => n+entry.2.owed f.collectionRule 0) 0
  if ordinary then Money.paymentDuty f.claim.creditor f.proposal.move.toParty (perform f.claim.item) confirmed else none

/-- Остаток ко времени перехода уже учитывает все предшествующие исполнения.
Для принадлежности права не требуется оценивать уведомление о состоявшемся
переходе применительно к платежам в этот или более поздний момент. -/
def File.onTransfer [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item) :=
  let stamp := f.proposal.move.effective
  let before : File Key Party Item := {f with payments := f.payments.filter (fun e => e.time.before stamp)}
  before.atTime stamp

/-- Установленный переход действительно существовавшего остатка может быть
использован в прежней модели передачи прав по независимой гарантии (§ 16). -/
def File.mainHistory [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (cut : Moment) : Except Issue (IndependentGuarantee.Cession.MainHistory Key Party) := do
  if f.completeThrough.before cut then throw .incompleteHistory
  if cut.before f.opening || !f.includesMove f.proposal.move.effective then throw .chronology
  if cut.before f.proposal.move.effective then return {completeThrough := some cut}
  let s ← f.onTransfer
  if s.splitAtTransfer then throw .partialTitle
  return {moves := if s.finding.passes then [f.proposal.move] else [],completeThrough := some cut}

end Obligations.ClaimTransfer
