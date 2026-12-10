import Obligations.IndependentGuarantee

/-! Сарбаш, гл. 3, § 14 (с. 175–178). Требование к гаранту, права из
других обязательств и одна декларация о зачёте. -/
namespace Obligations.IndependentGuarantee
namespace Independence
variable {Key Party Act : Type}

/-- При прежних условиях выплаты сама ссылка на другие договоры ничего
не меняет. Это верно и для гарантии с плавающим пределом. -/
theorem referencesAlone [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (day : Nat) (references : List Key) :
    ({g with relatedAgreements := references}).claim c q day = g.claim c q day := rfl

theorem noUnwrittenCondition [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (day : Nat)
    (evidence : Demand Key Party → Nat → Key → Option Bool) :
    ({g with requiredFacts := []}).claim {c with satisfies := evidence} q day =
      ({g with requiredFacts := []}).claim c q day := rfl

theorem onlyNamedEvidence [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (day : Nat)
    (other : Demand Key Party → Nat → Key → Option Bool)
    (agree : ∀ k ∈ g.requiredFacts, other q day k = c.satisfies q day k) :
    g.claim {c with satisfies := other} q day = g.claim c q day := by
  have same : ∀ ks : List Key, (∀ k ∈ ks, other q day k = c.satisfies q day k) →
      ks.map (other q day) = ks.map (c.satisfies q day) := by
    intro ks
    induction ks with
    | nil => intro _; rfl
    | cons k rest ih =>
      intro h
      simp only [List.map]
      rw [h k (by simp), ih (fun x hx => h x (by simp [hx]))]
  have window (time : Commencement.When) :
      ({c with satisfies := other}).windowAt g time = c.windowAt g time := rfl
  have dates (order : Option Nat) (time : Commencement.When) :
      ({c with satisfies := other}).presentationDates g q order time = c.presentationDates g q order time := rfl
  simp only [Terms.claim,Terms.exposure,Terms.exposureWithHistory,Case.receivedAt,window,dates,same g.requiredFacts agree]

structure Positions (Key Party : Type) where
  onPrincipalForAdvance : Except Issue (Option (Obligation Party (Transfer Key)))
  onPrincipalForFees : Option (Obligation Party (Transfer Key))
  onGuarantor : Except Issue (Option (Obligation Party (Transfer Key)))

structure DocumentsDue where
  deadline : Nat
  firstDelivery : UnilateralExercise.Delivery
  completeThrough : Option Nat

/-- Условие фрагмента гарантии: заказчик своевременно передал технические
документы. Время оценки не переносит оговорённую дату исполнения. -/
def DocumentsDue.timely (docs : DocumentsDue) (day : Nat) : Option Bool :=
  if let some first := docs.firstDelivery.day.filter (· ≤ day) then some (decide (first ≤ docs.deadline))
  else if docs.deadline ≤ day && docs.completeThrough.any (docs.deadline ≤ ·) then some false else none

inductive RefundStatus where
  | notPresentlyPayable | dueFrom (day : Nat) | unresolved

/-- В примере аванс отрабатывается по стоимости принятых единиц. Основание
и срок возврата его остатка устанавливаются в отношениях заказчика и
подрядчика. График комиссии и его платежи относятся к договору с банком. -/
def positions [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party) (c : Case Key Party)
    (q : Demand Key Party) (s : Supply Key Party Act) (source : Key → Option SupplyMeasure)
    (refundStatus : RefundStatus) (fees : Security.Installments Key Party) (feeCurrency : Key)
    (day : Nat) : Except Issue (Positions Key Party) := do
  let guaranteeCase ← s.caseFor g c source
  if fees.debtor != g.principal || fees.creditor != g.guarantor || fees.id = g.secured ||
      fees.id = g.id then throw .differentInstrument
  let refund : Except Issue Nat := match refundStatus with
    | .unresolved => .error .underlyingAssessment
    | .notPresentlyPayable => .ok 0
    | .dueFrom due => if day < due then .ok 0 else
        (s.amount .unearnedAdvance day).elim (.error .undeterminedQuantity) .ok
  return {
    onPrincipalForAdvance := refund.map (Money.paymentDuty g.principal g.beneficiary (Transfer.mk (.money s.currency)))
    onPrincipalForFees := (fees.position day).claim (Transfer.mk (.money feeCurrency))
    onGuarantor := if day < q.presentedOn then .ok none else g.claim guaranteeCase q day}

theorem refundDisputeLeavesGuarantee [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (s : Supply Key Party Act)
    (source : Key → Option SupplyMeasure) (one two : RefundStatus) (fees : Security.Installments Key Party)
    (currency : Key) (day : Nat) :
    (positions g c q s source one fees currency day).map Positions.onGuarantor =
      (positions g c q s source two fees currency day).map Positions.onGuarantor := by
  cases h : s.caseFor g c source <;>
    cases bad : (fees.debtor != g.principal || fees.creditor != g.guarantor ||
      fees.id = g.secured || fees.id = g.id) <;>
    simp only [positions,h,bind,Except.bind,bad,Bool.false_eq_true,if_false,if_true] <;> rfl

structure Assignment (Party : Type) where
  assignee : Party
  effectiveOn : Nat

/-- Одно действительное денежное встречное требование с единым сроком
доступности к зачёту. В payments учтены все надлежащие погашения того же
капитала, в том числе исполненные до уступки. -/
structure Active (Key Party : Type) where
  id : Key
  originalCreditor : Party
  debtor : Party
  currency : Key
  aroseOn : Nat
  readyFrom : Nat
  face : Nat
  assignment : Option (Assignment Party) := none
  payments : List RecipientPayment.AmountOnDay := []

def Active.holder (a : Active Key Party) (day : Nat) : Party :=
  match a.assignment with
  | some transfer => if transfer.effectiveOn ≤ day then transfer.assignee else a.originalCreditor
  | none => a.originalCreditor

def Active.balance (a : Active Key Party) (day : Nat) : Nat :=
  if day < a.aroseOn then 0 else a.face - Security.totalBy a.payments day

structure Permission (Key Party : Type) where
  guarantee : Key
  guarantor : Party
  beneficiary : Party
  effectiveOn : Nat
  scope : AssignedSetoff Key

structure Declaration (Key Party : Type) where
  id : Key
  guarantee : Key
  demand : Key
  activeClaim : Key
  sender : Party
  recipient : Party
  requested : Nat
  madeOn : Nat
  delivery : UnilateralExercise.Delivery

structure Offset (Key Party : Type) where
  active : Active Key Party
  declaration : Declaration Key Party
  /-- Когда банк вправе исполнить уже возникшее пассивное требование,
  в том числе досрочно, если это допускается в деле. -/
  passiveReadyFrom : Nat
  agreement : Option (Permission Key Party) := none
  /-- Прочие применимые запреты, например по ст. 411, проверены по делу. -/
  otherwiseBarred : Bool := false

inductive OffsetStatus where
  | pending | differentClaims | notMutual | barredBy370 | otherwiseBarred
  | noOutstandingAmount | credited
  deriving DecidableEq

inductive AssessmentIssue where
  | guarantee (issue : Issue) | chronology | conversionRequired | competingPerformance | interveningAssignment
  | conflictingDeclaration
  deriving DecidableEq

structure Settlement where
  status : OffsetStatus
  /-- Даты материального эффекта. Записи становятся известны только после
  доставки заявления и наступления соответствующего срока. -/
  credits : List RecipientPayment.AmountOnDay := []
  deriving DecidableEq

def Settlement.amount (settlement : Settlement) := settlement.credits.foldl (fun n entry => n + entry.amount) 0

private def Settlement.post (s : Settlement) (g : Terms Key Party) (q : Demand Key Party)
    (opening : Case Key Party) (mark : Option (OffsetMark Key) := none) : Case Key Party :=
  let entries := s.credits.map fun e =>
    Receipt.mk g.id q.id g.guarantor g.beneficiary g.subject e.day e.amount
  match mark with
  | none => {opening with receipts := opening.receipts ++ entries}
  | some m => {opening with offsets := opening.offsets ++ entries.map (fun r => ⟨r,m⟩)}

private def Offset.opening [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (c : Case Key Party) (q : Demand Key Party) :
    Except AssessmentIssue (Case Key Party) := do
  let n := z.declaration
  let own := fun (e : OffsetCredit Key Party) => e.receipt.guarantee = g.id &&
    e.receipt.guarantor = g.guarantor && e.mark.declaration = n.id
  if c.offsets.any (fun e => own e && (e.receipt.demand != q.id || n.demand != q.id ||
      e.receipt.beneficiary != g.beneficiary || e.receipt.subject != g.subject ||
      n.guarantee != g.id || n.sender != g.guarantor || n.recipient != g.beneficiary ||
      e.mark.counterclaim != z.active.id || e.mark.counterclaim != n.activeClaim ||
      e.mark.requested != n.requested || e.mark.madeOn != n.madeOn || some e.mark.deliveredOn != n.delivery.day)) then
    throw .conflictingDeclaration
  return {c with offsets := c.offsets.filter (fun e => !own e)}

private def Active.netBalance [DecidableEq Key] [DecidableEq Party] (a : Active Key Party)
    (c : Case Key Party) (day : Nat) : Nat :=
  let previous := c.offsets.foldl (fun n e =>
    if e.receipt.day ≤ day && e.mark.knownOn ≤ day && e.mark.counterclaim = a.id &&
        e.receipt.beneficiary = a.debtor && e.receipt.subject = .money a.currency
    then n + e.receipt.quantity else n) 0
  a.balance day - previous

private def eligibleOn [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (day : Nat) : Except AssessmentIssue Nat := do
  let amount ← (g.exposure c q day).mapError AssessmentIssue.guarantee
  return amount.elim 0 Exposure.onDemand

def Offset.permissionFrom [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (sent declared : Nat) : Option Nat :=
  if z.active.originalCreditor != g.principal || z.active.assignment.isNone ||
      g.assignedSetoff.permits z.active.id then some sent
  else do
    let p ← z.agreement
    if p.guarantee = g.id && p.guarantor = g.guarantor && p.beneficiary = g.beneficiary &&
        p.scope.permits z.active.id && p.effectiveOn ≤ declared then some p.effectiveOn else none

theorem assignedNeedsPermission [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (sent declared : Nat) (origin : z.active.originalCreditor = g.principal)
    (assigned : z.active.assignment.isNone = false)
    (outside : g.assignedSetoff.permits z.active.id = false) (absent : z.agreement = none) :
    z.permissionFrom g sent declared = none := by
  simp [Offset.permissionFrom,origin,assigned,outside,absent]

/-- Та же сумма гасит встречный капитал и обязанность по предъявлению,
включая общий предел гарантии. -/
theorem equalReduction (cap paid same requested counter credited : Nat)
    (withinGuarantee : credited ≤ (netExposure cap paid same requested).onDemand)
    (withinCounter : credited ≤ counter) :
    (netExposure cap (paid+credited) (same+credited) requested).onDemand + credited =
      (netExposure cap paid same requested).onDemand ∧
    counter - credited + credited = counter := by
  simp only [netExposure] at *
  omega

/-- Одна определённая пара требований. Сумма на день, когда заявление
могло сработать, уже очищена от платежей. При обратном действии каждый
рубль относится к дате, когда для него имелось покрытие. Для твёрдого
предела и единого срока активного требования достаточно одной даты. -/
private def Offset.compute [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (c : Case Key Party) (q : Demand Key Party) (asOf : Nat) :
    Except AssessmentIssue Settlement := do
  let a := z.active
  let n := z.declaration
  let some delivered := n.delivery.day | return ⟨.pending,[]⟩
  if asOf < delivered then return ⟨.pending,[]⟩
  if delivered < n.madeOn || a.assignment.any (fun t => t.effectiveOn < a.aroseOn) then throw .chronology
  if n.guarantee != g.id || n.demand != q.id || n.activeClaim != a.id || a.id = g.id ||
      q.guarantee != g.id || n.sender != g.guarantor || n.recipient != g.beneficiary then
    return ⟨.differentClaims,[]⟩
  let some released ← (c.released g (.endOfDay n.madeOn)).mapError AssessmentIssue.guarantee | return ⟨.notMutual,[]⟩
  let sent := released.bound.day
  if a.aroseOn > n.madeOn || max sent q.presentedOn > n.madeOn ||
      a.debtor != g.beneficiary || a.holder n.madeOn != g.guarantor then return ⟨.notMutual,[]⟩
  let some permission := z.permissionFrom g sent n.madeOn | return ⟨.barredBy370,[]⟩
  if z.otherwiseBarred then return ⟨.otherwiseBarred,[]⟩
  if g.subject != .money a.currency then throw .conversionRequired
  let some dates ← (c.presentationDates g q (c.demandOrder q) (.endOfDay asOf)).mapError AssessmentIssue.guarantee
    | return ⟨.noOutstandingAmount,[]⟩
  let acquired := if a.originalCreditor = g.guarantor then a.aroseOn
    else a.assignment.elim a.aroseOn (fun t => t.effectiveOn)
  let ready := [a.aroseOn,a.readyFrom,acquired,permission,dates.delivered.day,z.passiveReadyFrom].foldl max sent
  let known := max ready delivered
  if asOf < known then return ⟨.pending,[]⟩
  if a.holder known != g.guarantor then throw .interveningAssignment
  -- История одного предъявления оценивается по сведениям, доступным
  -- при разрешении вопроса. Количество и денежные операции датируются
  -- своими исходными днями. Собственные основания отказа сохраняются.
  -- Для ретроспективной оценки используем уже известные к known записи
  -- с их датой материального эффекта. Исходные отметки знания сохраняются в деле.
  let hearing := {c with
    receipts := c.receivedAt known, offsets := []
    satisfies := fun demand _ => c.satisfies demand asOf}
  let limit := min n.requested (min (a.netBalance c known) (← eligibleOn g hearing q known))
  if limit = 0 then return ⟨.noOutstandingAmount,[]⟩
  let first := min limit (← eligibleOn g hearing q ready)
  let entry : RecipientPayment.AmountOnDay := ⟨ready,first⟩
  if first = limit then return ⟨.credited,[entry]⟩
  let mut remaining := limit - first
  let mut credits := if first = 0 then [] else [entry]
  for offset in List.range (known-ready) do
    let day := ready + offset + 1
    let withCredits := (Settlement.mk .credited credits).post g q hearing
    let part := min remaining (← eligibleOn g withCredits q day)
    if 0 < part then
      credits := credits ++ [⟨day,part⟩]
      remaining := remaining - part
    if remaining = 0 then break
  -- Если ранняя выплата исчерпала прежний предел, более позднее
  -- увеличение может не создать следующей части того же требования.
  if credits.isEmpty then return ⟨.noOutstandingAmount,[]⟩
  return ⟨.credited,credits⟩

/-- Проверяем, что датирование зачёта совместимо с уже зачисленными
платежами. При конкуренции исполнений сохраняется исходный журнал. -/
private def Offset.checkSettlement [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (c : Case Key Party) (q : Demand Key Party) (day : Nat) :
    Except AssessmentIssue Settlement := do
  let settled ← z.compute g c q day
  if settled.credits.isEmpty then return settled
  if z.active.netBalance c day < settled.amount then throw .competingPerformance
  let some dates ← (c.presentationDates g q (c.demandOrder q) (.endOfDay day)).mapError AssessmentIssue.guarantee
    | throw .competingPerformance
  let window ← (c.windowAt g (.forEvent dates.filed.day dates.filed.ordinal)).mapError AssessmentIssue.guarantee
  let booked := (c.receivedAt day).filter (fun r => r.guarantee = g.id && r.beneficiary = g.beneficiary &&
    r.guarantor = g.guarantor && r.subject = g.subject && r.quantity > 0 && r.day ≤ day &&
    window.any (fun w => w.first ≤ r.day))
  let booked ← booked.filterM (fun r => do
    return (← (c.windowAt g (.forEvent r.day (c.paymentOrder r))).mapError AssessmentIssue.guarantee).isSome)
  let forDemand := booked.foldl (fun n r => if r.demand = q.id then n + r.quantity else n) 0
  if q.requested < forDemand + settled.amount then throw .competingPerformance
  let ledger := settled.credits ++ booked.map (fun r => ⟨r.day,r.quantity⟩)
  for entry in ledger do
    if settled.credits.any (fun e => e.day ≤ entry.day) then
      let some cap := g.quantity.eval c.observed entry.day | throw (.guarantee .undeterminedQuantity)
      let total := Security.totalBy ledger entry.day
      if cap < total || (cap = total && ledger.any (fun later => entry.day < later.day)) then
        throw .competingPerformance
  return settled

def Offset.settle [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (c : Case Key Party) (q : Demand Key Party) (day : Nat) := do
  z.checkSettlement g (← z.opening g c q) q day

private def Offset.book (z : Offset Key Party) (s : Settlement) (g : Terms Key Party)
    (q : Demand Key Party) (opening : Case Key Party) : Case Key Party :=
  let known := s.credits.foldl (fun d e => max d e.day) (z.declaration.delivery.day.getD 0)
  let n := z.declaration
  s.post g q opening (some ⟨n.id,z.active.id,n.requested,n.madeOn,n.delivery.day.getD 0,known⟩)

/-- Восстановление журнала на дату знания по исходному требованию. Для
последующих предъявлений используется один и тот же полученный журнал. -/
def Offset.caseAt [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (c : Case Key Party) (original : Demand Key Party) (day : Nat) := do
  let opening ← z.opening g c original
  let settled ← z.checkSettlement g opening original day
  return z.book settled g original opening

structure Outcome (Key Party : Type) where
  settlement : Settlement
  onGuarantor : Option (Obligation Party (Transfer Key))
  /-- Непогашенный основной капитал и созревшее требование различимы. -/
  activeBalance : Nat
  onBeneficiary : Option (Obligation Party (Transfer Key))

/-- Каждый срез строится из исходных платежей и одной декларации. То же
зачисление доступно при проверке последующих требований по гарантии. -/
def Offset.accounts [DecidableEq Key] [DecidableEq Party] (z : Offset Key Party)
    (g : Terms Key Party) (c : Case Key Party) (q : Demand Key Party) (day : Nat) :
    Except AssessmentIssue (Outcome Key Party) := do
  let opening ← z.opening g c q
  let s ← z.checkSettlement g opening q day
  let a := z.active
  let posted := z.book s g q opening
  let rest := a.netBalance posted day
  let onBank ← if day < q.presentedOn then pure none else
    (g.claim posted q day).mapError AssessmentIssue.guarantee
  return ⟨s,onBank,rest,Money.paymentDuty a.debtor (a.holder day) (Transfer.mk (.money a.currency))
    (if a.readyFrom ≤ day then rest else 0)⟩

end Independence
end Obligations.IndependentGuarantee
