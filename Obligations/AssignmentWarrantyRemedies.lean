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

/-- Остаток возврата, ещё не отнесённый на конкретные расходы. При
разных единицах для положительного пересечения нужна отдельная оценка. -/
def Loss.allocateRefund [DecidableEq Item] (x : Loss Key Item) (unit : Option Item) (available : Nat) :
    Except Problem Nat :=
  if x.includedInRefund > x.actual-x.withoutBreach then .error .loss
  else if x.includedInRefund > available || (x.includedInRefund != 0 && unit != some x.item) then .error .allocation
  else .ok (available-x.includedInRefund)

theorem Loss.allocateRefund_exact [DecidableEq Item] (x : Loss Key Item) (unit : Option Item) (available left : Nat) :
    x.allocateRefund unit available = .ok left ↔
      x.includedInRefund ≤ x.actual-x.withoutBreach ∧ (x.includedInRefund ≠ 0 → unit = some x.item) ∧
      left + x.includedInRefund = available := by
  unfold Loss.allocateRefund
  split <;> rename_i h
  · constructor
    · intro impossible; contradiction
    · rintro ⟨bound,_,_⟩
      omega
  · split <;> rename_i gate
    · simp at gate
      constructor
      · intro impossible; contradiction
      · rintro ⟨_,units,amount⟩
        rcases gate with large | ⟨positive,wrong⟩
        · omega
        · exact False.elim (wrong (units positive))
    · simp at gate
      simp only [Except.ok.injEq]
      constructor
      · intro same
        exact ⟨by omega,gate.2,by omega⟩
      · intro facts
        omega

/-- Любая успешно сверенная последовательность расходов делит исходную
сумму возврата на нераспределённый остаток и все зачтённые пересечения. -/
theorem Loss.allocated_total [DecidableEq Item] (xs : List (Loss Key Item)) (unit : Option Item)
    (gross left : Nat)
    (checked : xs.foldlM (fun available x => x.allocateRefund unit available) gross = .ok left) :
    left + xs.foldr (fun x n => x.includedInRefund+n) 0 = gross := by
  induction xs generalizing gross with
  | nil => cases checked; rfl
  | cons x xs ih =>
    cases h : x.allocateRefund unit gross with
    | error err => simp [List.foldlM,h,bind,Except.bind] at checked
    | ok next =>
      have valid := (x.allocateRefund_exact unit gross next).mp h
      have tail := ih next (by simpa [List.foldlM,h,bind,Except.bind] using checked)
      simp only [List.foldr]
      omega

/-- Критерий успешного распределения на всех строках, уже отнесённых
к установленным нарушениям. Покрытие каждого расхода указывается отдельно. -/
theorem Loss.allocated_exact [DecidableEq Item] (xs : List (Loss Key Item)) (unit : Option Item)
    (gross left : Nat) :
    xs.foldlM (fun available x => x.allocateRefund unit available) gross = .ok left ↔
      (∀ x ∈ xs, x.includedInRefund ≤ x.actual-x.withoutBreach ∧
        (x.includedInRefund ≠ 0 → unit = some x.item)) ∧
      left + xs.foldr (fun x n => x.includedInRefund+n) 0 = gross := by
  induction xs generalizing gross with
  | nil => simp [List.foldlM,List.foldr,pure,Except.pure,eq_comm]
  | cons x xs ih =>
    simp only [List.mem_cons,forall_eq_or_imp,List.foldr]
    constructor
    · intro checked
      cases h : x.allocateRefund unit gross with
      | error => simp [List.foldlM,h,bind,Except.bind] at checked
      | ok next =>
        obtain ⟨bound,currency,spent⟩ := (x.allocateRefund_exact unit gross next).mp h
        obtain ⟨others,tail⟩ := (ih next).mp (by simpa [List.foldlM,h,bind,Except.bind] using checked)
        exact ⟨⟨⟨bound,currency⟩,others⟩,by omega⟩
    · rintro ⟨⟨⟨bound,currency⟩,others⟩,total⟩
      let next := gross-x.includedInRefund
      have h := (x.allocateRefund_exact unit gross next).mpr ⟨bound,currency,by dsimp [next]; omega⟩
      have tail := (ih next).mpr ⟨others,by dsimp [next]; omega⟩
      simpa [List.foldlM,h,bind,Except.bind] using tail

inductive Head (Key : Type) where | price | damage (cost : Key) deriving DecidableEq
structure Restored (Key Party Item : Type) where
  head : Head Key
  payer : Party
  recipient : Party
  item : Item
  units : Nat
  /-- При отсутствии отдельной даты подтверждения документ доступен с даты выплаты. -/
  knownOn : Option Moment := none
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

def Remedies.visibleLosses (d : Remedies Key Party Item) (asOf : Moment) :=
  d.losses.filter fun row => !asOf.before row.event.knownOn

def Remedies.visibleRestorations (d : Remedies Key Party Item) (asOf : Moment) :=
  d.restored.filter fun row => !asOf.before (row.event.knownOn.getD row.time)

structure Recovery (Item : Type) where
  returnItem : Option Item
  returnDue : Nat
  lossCurrency : Item
  lossDue : Nat
  deriving DecidableEq

/-- После проверки доступности документа учитываются реквизиты самой
операции. Для расхода сохраняем также признак нарушения хронологии. -/
private def lossRecord (row : Entry Key (Loss Key Item)) :=
  if row.event.knownOn.before row.time then row
  else {row with event := {row.event with knownOn := row.time}}

private def paymentRecord (row : Entry Key (Restored Key Party Item)) :=
  {row with event := {row.event with knownOn := none}}

/-- Первая доступная копия операции определяет место в журнале. -/
private def unique [DecidableEq Key] [DecidableEq E] (record : Entry Key E → Entry Key E)
    (rows : List (Entry Key E)) (id : Key) (cut : Moment) : Except Problem (List (Entry Key E)) := do
  let applicable := ((rows.filter (fun x => x.right == id && !cut.before x.time)).map record).eraseDups
  let ids := applicable.map Entry.id
  if ids.eraseDups.length != ids.length then throw .settlement
  return applicable

private theorem erase_repeat [DecidableEq α] (pre middle : List α) (x : α) (rest : List α) :
    (pre ++ x :: (middle ++ x :: rest)).eraseDups = (pre ++ x :: (middle ++ rest)).eraseDups := by
  have skipCopy (acc : List α) (seen : acc.elem x = true) :
      List.eraseDups.loop (middle ++ x :: rest) acc = List.eraseDups.loop (middle ++ rest) acc := by
    induction middle generalizing acc with
    | nil => simp [List.eraseDups.loop,seen]
    | cons h t ih =>
      cases gate : acc.elem h <;> simp only [List.cons_append,List.eraseDups.loop,gate]
      · apply ih
        cases eq : x == h <;> simp [List.elem,seen,eq]
      · exact ih _ seen
  have loop (acc : List α) :
      List.eraseDups.loop (pre ++ x :: (middle ++ x :: rest)) acc =
      List.eraseDups.loop (pre ++ x :: (middle ++ rest)) acc := by
    induction pre generalizing acc with
    | nil =>
      cases seen : acc.elem x <;> simp only [List.nil_append,List.eraseDups.loop,seen]
      · exact skipCopy _ (by simp [List.elem])
      · exact skipCopy _ seen
    | cons h t ih =>
      cases seen : acc.elem h <;> simp [List.eraseDups.loop,seen,ih]
  exact loop []

private theorem filter_parts (p : α → Bool) (pre rest : List α) :
    (pre ++ rest).filter p = pre.filter p ++ rest.filter p := by
  induction pre with
  | nil => rfl
  | cons h t ih => cases gate : p h <;> simp [List.filter,gate,ih]

private theorem unique_repeat [DecidableEq Key] [DecidableEq E] (record : Entry Key E → Entry Key E)
    (pre middle rest : List (Entry Key E)) (a b : Entry Key E) (id : Key) (cut : Moment)
    (same : record a = record b) (right : a.right = b.right) (time : a.time = b.time) :
    unique record (pre ++ a :: (middle ++ b :: rest)) id cut = unique record (pre ++ a :: (middle ++ rest)) id cut := by
  cases gate : (b.right == id && !cut.before b.time) <;>
    simp only [unique,filter_parts,List.filter_cons,right,time,gate,Bool.false_eq_true,if_false,if_true,
      List.map_append,List.map_cons,same,erase_repeat]

/-- Остаток дополнительных убытков по индивидуальным статьям расходов. -/
def lossBalance [DecidableEq Key] (losses : List (Key × (Moment × Nat))) (paid : List (Key × Nat)) :=
  losses.foldr (fun row total => (row.2.2-(paid.lookup row.1).getD 0)+total) 0

/-- Отнесение выплаты к одному расходу в проверенном журнале. -/
def creditLoss [DecidableEq Key] (losses : List (Key × (Moment × Nat))) (paid : List (Key × Nat))
    (id : Key) (atTime : Moment) (units : Nat) : Except Problem (List (Key × Nat)) := do
  let some (incurred,amount) := losses.lookup id | throw .settlement
  let total := (paid.lookup id).getD 0+units
  if atTime.before incurred || total > amount then throw .settlement
  return (id,total) :: paid.filter (fun row => row.1 != id)

/-- Одна сверенная строка общего журнала возврата цены и выплат по убыткам. -/
def postRestoration [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (seller buyer : Party) (currency : Item) (priceItem : Option Item) (refundFrom : Option Moment)
    (losses : List (Key × (Moment × Nat))) (state : Nat × List (Key × Nat))
    (row : Entry Key (Restored Key Party Item)) : Except Problem (Nat × List (Key × Nat)) := do
  let x := row.event
  if x.payer != seller || x.recipient != buyer then throw .settlement
  match x.head with
  | .price =>
    if priceItem != some x.item || !refundFrom.any (fun t => !row.time.before t) then throw .settlement
    return (state.1+x.units,state.2)
  | .damage id =>
    if x.item != currency then throw .settlement
    let paid ← creditLoss losses state.2 id row.time x.units
    return (state.1,paid)

def Case.recovery [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (d : Remedies Key Party Item) (cut asOf : Moment) : Except Problem (Recovery Item) := do
  let b := c.book
  if d.deal != c.deal || d.version != c.version || d.right != c.right || d.seller != b.contract.assignor ||
      d.buyer != b.contract.assignee then throw .source
  let reviewed ← c.review cut asOf
  let result : Recovery Item := ⟨b.contract.basis.unit,0,d.currency,0⟩
  if reviewed.breaches.isEmpty then
    -- Проводка, уже отнесённая к возврату цены или к убыткам по этому праву,
    -- требует соответствующего основания на том же срезе.
    if (d.visibleRestorations asOf).any (fun row => row.right == c.right && !cut.before row.time && row.event.units != 0) then
      throw .settlement
    return result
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
  let mut availableRefund := gross
  let mut losses : List (Key × (Moment × Nat)) := []
  for row in ← unique lossRecord (d.visibleLosses asOf) c.right cut do
    let x := row.event
    let some onset := reviewed.breaches.lookup x.cause | continue
    if row.time.before onset || x.knownOn.before row.time || x.item != d.currency then throw .loss
    availableRefund ← x.allocateRefund result.returnItem availableRefund
    losses := (row.id,(row.time,x.increment)) :: losses
  let repayments ← unique paymentRecord (d.visibleRestorations asOf) c.right cut
  let (returned,paidLosses) ← repayments.foldlM
    (postRestoration d.seller d.buyer d.currency result.returnItem refundFrom losses) (0,[])
  if returned > gross then throw .settlement
  let netLoss := lossBalance losses paidLosses
  return {result with returnDue := gross-returned,lossDue := netLoss}

/-- Замена двух журналов сохраняет весь результат (в том числе ошибку),
если на выбранную дату доступны те же записи в том же порядке. -/
theorem Case.recovery_visible [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Remedies Key Party Item) (cut asOf : Moment)
    (losses : List (Entry Key (Loss Key Item))) (restored : List (Entry Key (Restored Key Party Item)))
    (sameLoss : losses.filter (fun row => !asOf.before row.event.knownOn) = d.visibleLosses asOf)
    (sameRestored : restored.filter (fun row => !asOf.before (row.event.knownOn.getD row.time)) =
      d.visibleRestorations asOf) :
    c.recovery {d with losses,restored} cut asOf = c.recovery d cut asOf := by
  have loss : ({d with losses,restored} : Remedies Key Party Item).visibleLosses asOf = d.visibleLosses asOf := sameLoss
  have paid : ({d with losses,restored} : Remedies Key Party Item).visibleRestorations asOf =
      d.visibleRestorations asOf := sameRestored
  simp only [Case.recovery,loss,paid]

/-- Вставка второго доступного подтверждения платежа после первого
сохраняет расчёт при любых остальных строках журнала и условиях договора. -/
theorem Case.recovery_repeat_payment_after [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Remedies Key Party Item) (cut asOf : Moment)
    (pre middle rest : List (Entry Key (Restored Key Party Item))) (row : Entry Key (Restored Key Party Item))
    (stamp : Moment) (original : asOf.before (row.event.knownOn.getD row.time) = false)
    (confirmed : asOf.before stamp = false) :
    let copy := {row with event := {row.event with knownOn := some stamp}}
    c.recovery {d with restored := pre ++ row :: (middle ++ copy :: rest)} cut asOf =
      c.recovery {d with restored := pre ++ row :: (middle ++ rest)} cut asOf := by
  let copy := {row with event := {row.event with knownOn := some stamp}}
  let visible := fun (x : Entry Key (Restored Key Party Item)) => !asOf.before (x.event.knownOn.getD x.time)
  let positive := fun (x : Entry Key (Restored Key Party Item)) =>
    x.right == c.right && !cut.before x.time && x.event.units != 0
  have observed : visible row = true := by simp [visible,original]
  have observedCopy : visible copy = true := by simp [visible,copy,confirmed,Option.getD]
  have twice := unique_repeat paymentRecord (pre.filter visible) (middle.filter visible) (rest.filter visible) row copy c.right cut rfl rfl rfl
  have anyParts (a b : List (Entry Key (Restored Key Party Item))) :
      (a ++ b).any positive = (a.any positive || b.any positive) := by
    induction a with
    | nil => rfl
    | cons h t ih => simp [List.any,ih,Bool.or_assoc]
  have anyCopy (xs : List (Entry Key (Restored Key Party Item))) :
      (xs ++ row :: (middle.filter visible ++ copy :: rest.filter visible)).any positive =
      (xs ++ row :: (middle.filter visible ++ rest.filter visible)).any positive := by
    cases h : positive row <;>
      simp [anyParts,List.any,show positive copy = positive row from rfl,h]
  dsimp only
  simp only [Case.recovery,Remedies.visibleRestorations,filter_parts,List.filter_cons,
    show (!asOf.before (row.event.knownOn.getD row.time)) = true from observed,
    show (!asOf.before ((some stamp).getD row.time)) = true from observedCopy,if_true,twice,anyCopy,Remedies.visibleLosses] <;> rfl

/-- Вставка второго доступного подтверждения платежа вслед за первым
сохраняет расчёт при любых остальных строках журнала и условиях договора. -/
theorem Case.recovery_repeat_payment [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Remedies Key Party Item) (cut asOf : Moment)
    (pre rest : List (Entry Key (Restored Key Party Item))) (row : Entry Key (Restored Key Party Item))
    (stamp : Moment) (original : asOf.before (row.event.knownOn.getD row.time) = false)
    (confirmed : asOf.before stamp = false) :
    let copy := {row with event := {row.event with knownOn := some stamp}}
    c.recovery {d with restored := pre ++ row :: copy :: rest} cut asOf =
      c.recovery {d with restored := pre ++ row :: rest} cut asOf := by
  exact c.recovery_repeat_payment_after d cut asOf pre [] rest row stamp original confirmed

/-- Повторное подтверждение расхода с корректной датой не создаёт
второго убытка, в том числе при наличии промежуточных документов. -/
theorem Case.recovery_repeat_loss [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Remedies Key Party Item) (cut asOf : Moment)
    (pre middle rest : List (Entry Key (Loss Key Item))) (row : Entry Key (Loss Key Item)) (stamp : Moment)
    (original : asOf.before row.event.knownOn = false) (confirmed : asOf.before stamp = false)
    (valid : row.event.knownOn.before row.time = false) (laterValid : stamp.before row.time = false) :
    let copy := {row with event := {row.event with knownOn := stamp}}
    c.recovery {d with losses := pre ++ row :: (middle ++ copy :: rest)} cut asOf =
      c.recovery {d with losses := pre ++ row :: (middle ++ rest)} cut asOf := by
  let copy := {row with event := {row.event with knownOn := stamp}}
  let visible := fun (x : Entry Key (Loss Key Item)) => !asOf.before x.event.knownOn
  have same : lossRecord row = lossRecord copy := by simp [lossRecord,copy,valid,laterValid]
  have twice := unique_repeat lossRecord (pre.filter visible) (middle.filter visible) (rest.filter visible)
    row copy c.right cut same rfl rfl
  dsimp only
  simp only [Case.recovery,Remedies.visibleLosses,filter_parts,List.filter_cons,original,confirmed,
    Bool.not_false,if_true,twice,Remedies.visibleRestorations] <;> rfl

def Recovery.duties (r : Recovery Item) (seller buyer : Party) (act : Item → Nat → Act) :=
  (r.returnItem.bind (fun i => Money.paymentDuty seller buyer (act i) r.returnDue),
   Money.paymentDuty seller buyer (act r.lossCurrency) r.lossDue)

/-- Обе обязанности по проверенному расчёту с участниками договора.
Для цены сохраняется предмет встречного предоставления по договору. -/
def Case.recoveryDuties [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Remedies Key Party Item) (cut known : Moment) :=
  (c.recovery d cut known).map fun r =>
    r.duties c.book.contract.assignor c.book.contract.assignee (fun item amount => (item,amount))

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
