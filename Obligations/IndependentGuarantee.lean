import Obligations.Surety
import Obligations.GuaranteeCorrection
import Obligations.GuaranteeRelease

/-! Сарбаш, гл. 3, § 13 (с. 169–175). Текст гарантии, установленные факты
и отдельная обязанность гаранта перед бенефициаром. -/
namespace Obligations.IndependentGuarantee
open PerformanceTerm

variable {Key Party : Type}

inductive Issuer where
  | bank | otherCreditInstitution | commercialOrganization | other
  deriving DecidableEq

inductive Kind where | bankGuarantee | commercialGuarantee deriving DecidableEq

def Issuer.independentKind : Issuer → Option Kind
  | .bank | .otherCreditInstitution => some .bankGuarantee
  | .commercialOrganization => some .commercialGuarantee
  | .other => none

inductive Medium where | oral | paper | electronic deriving DecidableEq

/-- Оговорки о действиях самого гаранта по ст. 371. Для специального
способа связи в деле устанавливается согласованный идентификатор канала. -/
inductive VariationForm (Key : Type) where
  | written | specified (medium : Medium) (channel : Key) | oral
  deriving DecidableEq

inductive PowerScope where
  | revoke | changeAmount | reduceFixed | fixedUpTo (maximum : Nat)
  | changeExpiry | changeCallEvent | changeRequiredFacts | changeSetoff | changeAssignment | changeLiabilityLimit
  deriving DecidableEq

structure ReservedPower (Key : Type) where
  scope : PowerScope
  withAssent : Bool := false
  condition : Option Key := none
  form : Option (VariationForm Key) := none
  includesEarlierDemands : Bool := false

/-- Ст. 372. Общее разрешение уступки само по себе сохраняет требование согласия. -/
inductive AssignmentClause where
  | prohibited | withConsent | withoutConsent
  deriving DecidableEq

structure Writing (Party : Type) where
  medium : Medium
  /-- Содержание можно достоверно восстановить, подлинность выдачи проверена
  применимым способом. Носитель сам по себе ничего не удостоверяет. -/
  reliableTerms : Bool
  authenticatedIssuer : Option Party

inductive Quantity (Key : Type) where
  | fixed (amount : Nat)
  | observed (source : Key)
  | add (a b : Quantity Key)
  | subtract (base reduction : Quantity Key)
  | atMost (ceiling : Nat) (rule : Quantity Key)
  | fromDay (day : Nat) (before after : Quantity Key)
  deriving DecidableEq

/-- Значения приводятся к одной согласованной единице. Источник определяется
текстом, а день — моментом исполнения гарантом. Неполный ряд оставляет
значение неизвестным. Вычитание ограничено нулём. -/
def Quantity.eval (read : Key → Nat → Option Nat) (day : Nat) : Quantity Key → Option Nat
  | .fixed n => some n
  | .observed key => read key day
  | .add a b => do return (← a.eval read day) + (← b.eval read day)
  | .subtract a b => do return (← a.eval read day) - (← b.eval read day)
  | .atMost cap a => (a.eval read day).map (min cap)
  | .fromDay start a b => if day < start then a.eval read day else b.eval read day

inductive Expiry where
  | dated (last : Nat)
  | daysFromStart (count : Nat) (positive : 0 < count)

structure Validity (Key : Type) where
  start : Start Key := .dispatch
  expiry : Expiry

def Validity.windowFrom (v : Validity Key) (sent anchor : Nat) (cal : Calendar) : Option Window :=
  let opened := max sent anchor
  let last := match v.expiry with
    | .dated day => cal.lastDay day
    | .daysFromStart n valid => ((Allowance.calendarDays n valid).window cal anchor).last
  if h : opened ≤ last then some ⟨opened,last,h⟩ else none

/-- Подневный расчёт по установленной дате отправки и общему событию.
Для дополнительных оговорок нужна история выдачи в Case.windowAt. -/
def Validity.period (v : Validity Key) (sent : Nat) (event : Key → Trigger)
    (cal : Calendar) (asOf : Nat) : Option Window := do
  if asOf < sent then none else
    let anchor ← match v.start with
      | .dispatch => some sent
      | .dated d => some d
      | .event key => (event key).dateAsOf asOf
      | _ => none
    v.windowFrom sent anchor cal

inductive AssignedSetoff (Key : Type) where
  | prohibited | specified (claims : List Key) | anyFromPrincipal
  deriving DecidableEq

def AssignedSetoff.permits [DecidableEq Key] (claim : Key) : AssignedSetoff Key → Bool
  | .prohibited => false
  | .specified claims => claims.contains claim
  | .anyFromPrincipal => true

/-- Объём прямо истолкованной оговорки об ответственности гаранта.
При общем пределе вначале учитывается основное исполнение по гарантии. -/
inductive LiabilityLimit where
  | ordinary
  | additional (maximum : Nat)
  | includingPrincipal (maximum : Nat)
  | interpretationRequired
  deriving DecidableEq

/-- Незаполненное поле означает, что условие пока не удалось установить.
Условие о бенефициаре в частности может быть установлено из обстоятельств
выдачи по п. 2 Обзора ВС от 05.06.2019. -/
structure Document (Key Party : Type) where
  id : Key
  issuerKind : Issuer
  writing : Writing Party
  issueDate : Option Nat
  principal : Option Party
  beneficiary : Option Party
  guarantor : Option Party
  secured : Option Key
  subject : Subject Key
  quantity : Option (Quantity Key)
  validity : Option (Validity Key)
  callEvent : Option Key
  relatedAgreements : List Key := []
  /-- Дополнительные условия выплаты, включённые в саму гарантию.
  В дело вносятся условия после проверки их действительности и толкования. -/
  requiredFacts : List Key := []
  assignedSetoff : AssignedSetoff Key := .prohibited
  reservedPowers : List (ReservedPower Key) := []
  assignment : AssignmentClause := .prohibited
  presentation : Presentation.Policy Key := {}
  /-- Особый срок рассмотрения требования в календарных днях. -/
  reviewDays : Option Nat := none
  liabilityLimit : LiabilityLimit := .ordinary
  returnRequired : Bool := false

structure Terms (Key Party : Type) where
  id : Key
  kind : Kind
  issued : Nat
  principal : Party
  beneficiary : Party
  guarantor : Party
  secured : Key
  subject : Subject Key
  quantity : Quantity Key
  validity : Validity Key
  callEvent : Key
  relatedAgreements : List Key := []
  requiredFacts : List Key := []
  assignedSetoff : AssignedSetoff Key := .prohibited
  reservedPowers : List (ReservedPower Key) := []
  assignment : AssignmentClause := .prohibited
  /-- Первоначальный бенефициар при исследовании фактов выдачи после уступки. -/
  originalBeneficiary : Option Party := none
  presentation : Presentation.Policy Key := {}
  reviewDays : Option Nat := none
  liabilityLimit : LiabilityLimit := .ordinary
  returnRequired : Bool := false

inductive Issue where
  | writing | issuerUnknown | issuerUnverified | issueDate | principal | beneficiary | conflictingBeneficiary
  | partiesCoincide | securedDuty | quantityClause | duration | callEvent
  | undeterminedQuantity | performanceNeedsAdaptation | chronology | differentInstrument
  | requiresIndependentRules | suretyTerms (why : Surety.Issue) | conditionEvidence | underlyingAssessment
  | commencement (why : Commencement.Issue)
  | presentation (why : Presentation.Issue)
  deriving DecidableEq

private def required (issue : Issue) : Option α → Except Issue α
  | some value => .ok value
  | none => .error issue

inductive Review (Key Party : Type) where
  | independent (terms : Terms Key Party)
  | suretyRules (document : Document Key Party)

/-- Внешний источник указывается только при достоверно установленной личности
бенефициара. Для другого вида эмитента квалификация поручительства имеет
свои условия, включая форму, содержание и заключение договора. -/
def Document.review [DecidableEq Party] (d : Document Key Party)
    (identifiedBeneficiary : Option Party := none) : Except Issue (Review Key Party) := do
  if d.beneficiary.any (fun named => identifiedBeneficiary.any (· != named)) then throw .conflictingBeneficiary
  let identified := d.beneficiary.orElse fun _ => identifiedBeneficiary
  let some kind := d.issuerKind.independentKind | return .suretyRules {d with beneficiary := identified}
  if d.writing.medium = .oral || !d.writing.reliableTerms then throw .writing
  let issuer ← required .issuerUnknown d.guarantor
  if d.writing.authenticatedIssuer != some issuer then throw .issuerUnverified
  let date ← required .issueDate d.issueDate
  let principal ← required .principal d.principal
  let beneficiary ← required .beneficiary identified
  if issuer = principal || issuer = beneficiary || principal = beneficiary then throw .partiesCoincide
  return .independent {
    id := d.id, kind, issued := date, principal, beneficiary, guarantor := issuer
    secured := ← required .securedDuty d.secured, subject := d.subject
    quantity := ← required .quantityClause d.quantity, validity := ← required .duration d.validity
    callEvent := ← required .callEvent d.callEvent, relatedAgreements := d.relatedAgreements
    requiredFacts := d.requiredFacts, assignedSetoff := d.assignedSetoff, reservedPowers := d.reservedPowers,
    assignment := d.assignment, originalBeneficiary := some beneficiary, presentation := d.presentation,
    reviewDays := d.reviewDays, liabilityLimit := d.liabilityLimit, returnRequired := d.returnRequired}

/-- Доказанная просьба принципала и удостоверенная отправка именно этого
документа указанному им бенефициару. Это один из способов восполнить
пропуск имени по обстоятельствам выдачи (п. 2 Обзора ВС). -/
structure Request (Key Party : Type) where
  principal : Party
  guarantor : Party
  beneficiary : Party
  secured : Key
  onDay : Nat

structure Dispatch (Key Party : Type) where
  document : Key
  fromParty : Party
  toParty : Party
  onDay : Nat

def Document.reviewWithDispatch [DecidableEq Key] [DecidableEq Party] (d : Document Key Party)
    (request : Request Key Party) (sent : Dispatch Key Party) : Except Issue (Review Key Party) := do
  if sent.document != d.id || d.guarantor != some sent.fromParty || request.guarantor != sent.fromParty ||
      d.principal != some request.principal || d.secured != some request.secured then throw .differentInstrument
  if sent.onDay < request.onDay || d.issueDate.any (fun day => sent.onDay < day) then throw .chronology
  if request.beneficiary != sent.toParty then throw .conflictingBeneficiary
  d.review (some sent.toParty)

structure OffsetMark (Key : Type) where
  declaration : Key
  counterclaim : Key
  requested : Nat
  madeOn : Nat
  deliveredOn : Nat
  knownOn : Nat
  deriving DecidableEq

/-- Запись об исполнении только по данной гарантии и предъявлению. Номер
предъявления уникален внутри гарантии. Единицы задаются предметом. -/
structure Receipt (Key Party : Type) where
  guarantee : Key
  demand : Key
  guarantor : Party
  beneficiary : Party
  subject : Subject Key
  day : Nat
  quantity : Nat

structure OffsetCredit (Key Party : Type) where
  receipt : Receipt Key Party
  mark : OffsetMark Key

/-- Вступившее в силу решение, которым именно в защите данного требования
отказано вследствие установленного судом злоупотребления бенефициара. -/
structure AbuseFinding (Key Party : Type) where
  guarantee : Key
  demand : Key
  beneficiary : Party
  guarantor : Party
  bindingOn : Nat

structure Case (Key Party : Type) where
  /-- Ранее установленная дата отправки или передачи для подневных дел. -/
  sentOn : Option Nat
  calendar : Calendar := {}
  event : Key → Trigger := fun _ => ⟨none,none⟩
  observed : Key → Nat → Option Nat := fun _ _ => none
  receipts : List (Receipt Key Party) := []
  /-- Для неденежного предмета отдельно установлена применимость проверяемых
  правил с учётом существа отношений. -/
  ordinaryNoncashRules : Bool := false
  /-- Самостоятельно установленное прекращение (например, освобождение гаранта). -/
  dischargedOn : Option Nat := none
  /-- Результат проверки конкретного условия данного предъявления по сведениям,
  доступным на дату оценки. Значение none оставляет вывод открытым. -/
  satisfies : Demand Key Party → Nat → Key → Option Bool := fun _ _ _ => none
  abuseFindings : List (AbuseFinding Key Party) := []
  offsets : List (OffsetCredit Key Party) := []
  issueHistory : Option (Commencement.History Key Party) := none
  handedToPrincipal : Option Surety.Moment := none
  paymentOrder : Receipt Key Party → Option Nat := fun _ => none
  demandOrder : Demand Key Party → Option Nat := fun _ => none
  /-- В прежних делах надлежащее предъявление уже установлено. Для
  исследования самих документов задаётся журнал, в том числе пустой. -/
  filings : Option (List (Presentation.Filing Key Party)) := none
  corrections : List (Presentation.Corrections Key Party) := []

private def Terms.issuanceParties (g : Terms Key Party) : Commencement.Parties Party :=
  ⟨g.guarantor,g.originalBeneficiary.getD g.beneficiary,g.principal⟩

private def Case.releaseByReceipt (c : Case Key Party) (g : Terms Key Party) (arrived : Surety.Moment) :
    Except Issue (Option Commencement.Release) := do
  if arrived.day < g.issued then throw (.commencement .predatesDocument)
  if let some day := c.sentOn then
    if day > arrived.day || day < g.issued then throw (.commencement .conflictingDispatch)
    return some (.recorded ⟨day,none⟩)
  return some (.byReceipt (.exact arrived))

def Case.released [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (g : Terms Key Party) (q : Commencement.When) : Except Issue (Option Commencement.Release) := do
  if let some history := c.issueHistory then
    let history := match c.handedToPrincipal with
      | none => history
      | some t => {history with entries := ⟨g.id,g.guarantor,g.principal,t,.handedOver,true⟩ :: history.entries}
    let outgoing := history.release g.id g.issuanceParties q
    if let .ok (some time) := outgoing then
      if time.day < g.issued then throw (.commencement .predatesDocument)
      let receipt ← (history.first g.id (.atMoment time) (history.receivedBy g.issuanceParties)).mapError Issue.commencement
      if let some earlier := receipt then
        if earlier.before time then return ← c.releaseByReceipt g earlier
      if c.sentOn.any (· != time.day) then throw (.commencement .conflictingDispatch)
      return some (.recorded (.exact time))
    if let .error issue := outgoing then
      if issue != .incomplete then throw (.commencement issue)
    let receipt ← (history.first g.id q (history.receivedBy g.issuanceParties)).mapError Issue.commencement
    if let some arrived := receipt then return ← c.releaseByReceipt g arrived
    if let .error issue := outgoing then throw (.commencement issue)
    if c.sentOn.any (· < q.day) then throw (.commencement .conflictingDispatch)
    if let .endOfDay day := q then
      if c.sentOn = some day then throw (.commencement .conflictingDispatch)
    return none
  if let some t := c.handedToPrincipal then
    if t.day < g.issued then throw (.commencement .predatesDocument)
    if c.sentOn.any (fun day => t.day < day) then throw (.commencement .conflictingDispatch)
    if c.sentOn.isNone || c.sentOn = some t.day && t.withinDay = 0 then
      let hand := Commencement.Stamp.exact t
      if ← (hand.reached q).mapError Issue.commencement then return some (.recorded hand)
      return none
    if c.sentOn = some t.day && q.day = t.day then
      if let .atMoment instant := q then
        if !instant.before t then return some (.recorded ⟨t.day,none⟩)
  let some day := c.sentOn | return none
  if day < g.issued then throw (.commencement .predatesDocument)
  let stamp : Commencement.Stamp := ⟨day,none⟩
  if ← (stamp.reached q).mapError Issue.commencement then return some (.recorded stamp)
  return none

structure Opening where
  released : Commencement.Release
  anchor : Commencement.Stamp
  deriving DecidableEq

/-- Возникновение обязательства на данный момент. Истечение срока
предъявления и прекращение вследствие полного исполнения проверяются отдельно. -/
def Case.opening [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (g : Terms Key Party) (q : Commencement.When) : Except Issue (Option Opening) := do
  if let .dated start := g.validity.start then
    if q.day < start then return none
  let some release ← c.released g q | return none
  let sent := release.bound
  if let .dispatch := g.validity.start then
    match release with
    | .recorded s => return some ⟨release,s⟩
    | .byReceipt _ => throw (.commencement .releaseDateUnproved)
  let anchor ← match g.validity.start with
    | .dated day => pure (some (Commencement.Stamp.exact ⟨day,0⟩))
    | .event key => pure (((c.event key).dateAsOf q.day).map (fun day => ⟨day,none⟩))
    | rule => do
      let some h := c.issueHistory | throw (.commencement .incomplete)
      (h.additional g.id g.issuanceParties sent q rule).mapError Issue.commencement
  let some start := anchor | return none
  if !(← (start.reached q).mapError Issue.commencement) then return none
  if let .byReceipt latest := release then
    if !(← (latest.reached (.forEvent start.day start.ordinal)).mapError Issue.commencement) then
      throw (.commencement .releaseDateUnproved)
  return some ⟨release,start⟩

def Case.windowAt [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (g : Terms Key Party) (q : Commencement.When) : Except Issue (Option Window) := do
  let some opening ← c.opening g q | return none
  return g.validity.windowFrom opening.released.bound.day opening.anchor.day c.calendar

theorem defaultCommencesAtRelease [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (g : Terms Key Party) (q : Commencement.When) (s : Commencement.Stamp)
    (rule : g.validity.start = .dispatch) (released : c.released g q = .ok (some (.recorded s))) :
    c.opening g q = .ok (some ⟨.recorded s,s⟩) := by
  simp [Case.opening,rule,released,bind,Except.bind,pure,Except.pure]

def Case.receivedAt (c : Case Key Party) (day : Nat) : List (Receipt Key Party) :=
  c.receipts ++ (c.offsets.filter (fun e => e.mark.knownOn ≤ day)).map OffsetCredit.receipt

def Case.correction [DecidableEq Key] (c : Case Key Party) (guarantee demand : Key) :
    Except Issue (Option (Presentation.Corrections Key Party)) := do
  match c.corrections.filter (fun h => h.guarantee = guarantee && h.demand = demand) with
  | [] => return none
  | [h] => return some h
  | _ => throw (.presentation .duplicate)

def Case.filing [DecidableEq Key] (c : Case Key Party) (guarantee demand : Key)
    (asOf : Option Commencement.When := none) :
    Except Issue (Presentation.Filing Key Party) := do
  let some records := c.filings | throw (.presentation .recordMissing)
  match records.filter (fun f => f.main.guarantee = guarantee && f.main.demand = demand) with
  | [f] =>
    if let some t := asOf then
      if let some h ← c.correction guarantee demand then
        let mut last := none
        for r in h.earlier do
          let v := r.version.main
          if v.guarantee != guarantee || v.demand != demand || !v.sent.before f.main.sent ||
              last.any (fun prev : Surety.Moment => !prev.before v.sent) then throw (.presentation .correctionScope)
          last := some v.sent
        return h.versionAt f t
    return f
  | [] => throw (.presentation .recordMissing)
  | _ => throw (.presentation .duplicate)

def Case.filedAt [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (raw : Presentation.Filing Key Party)
    (policy : Presentation.Policy Key) (times : Presentation.Times) (asOf : Commencement.When) :
    Except Issue Presentation.Arrival := do
  let ordinary := times.filed policy.deadline
  let some h ← c.correction raw.main.guarantee raw.main.demand | return ordinary
  (h.filed raw policy ordinary asOf).mapError Issue.presentation

def Terms.assessPresentation [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (f : Presentation.Filing Key Party) (record : Presentation.Record Key)
    (asOf : Commencement.When) : Except Issue (Presentation.Assessment Key) := do
  if f.main.guarantee != g.id || f.subject != g.subject then return .defective .differentInstrument
  if f.main.toParty != g.guarantor then return .defective .wrongParties
  match record with
  | .notSent => return .notSent
  | .defective why => return .defective why
  | .assembled times =>
    if f.ground != g.callEvent then return .defective .differentEvent
    match ← c.filedAt f g.presentation times asOf with
    | .atTime t =>
      if f.main.fromParty != g.beneficiary then return .defective .wrongParties
      let some window ← c.windowAt g (.atMoment t) | return .outsidePeriod
      return g.presentation.atFiling window.last t times.arrived
    | other =>
      if let some window ← c.windowAt g asOf then
        if !g.presentation.withinDeadline window.last times.sent then return .outsidePeriod
        if other = .waiting then
          if window.last < asOf.day then return .outsidePeriod
          if window.last = asOf.day then
            match asOf with
            | .endOfDay _ => return .outsidePeriod
            | .atMoment t => if g.presentation.lastOrdinal.any (· ≤ t.withinDay) then return .outsidePeriod
            | _ => pure ()
      return if other = .unknown then .receiptUnproved none else .inTransit none

structure PresentationDates where
  filed : Commencement.Stamp
  delivered : Commencement.Stamp

/-- В подневном деле без журнала сохранена ранее принятая предпосылка
надлежащего предъявления. При специальных условиях или наличии журнала
для расчёта нужны документы именно этого требования. -/
def Case.presentationDates [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (g : Terms Key Party) (q : Demand Key Party) (order : Option Nat) (asOf : Commencement.When) :
    Except Issue (Option PresentationDates) := do
  if c.filings.isNone && g.presentation = {} then
    let stamp : Commencement.Stamp := ⟨q.presentedOn,order⟩
    return some ⟨stamp,stamp⟩
  let f ← c.filing g.id q.id (some asOf)
  let material ← (f.inspect g.presentation asOf).mapError Issue.presentation
  match ← g.assessPresentation c f material asOf with
  | .complete atTime delivered =>
    if f.demandAt atTime != q || order.any (· != atTime.withinDay) then throw (.presentation .recordMismatch)
    return some ⟨.exact atTime,.exact delivered⟩
  | .receiptUnproved _ => throw (.presentation .delivery)
  | _ => return none

/-- Предъявление предполагается надлежащим по форме, представленным документам
и способу доставки. Для числа в результате установлены гарантийный случай,
отсутствие иных оснований отказа и прекращения. Проверки последующих
параграфов могут уточнить эти исходные факты. -/
structure Exposure where
  grossLimit : Nat
  remainingLimit : Nat
  onDemand : Nat
  deriving DecidableEq

def netExposure (limit totalPaid sameDemandPaid requested : Nat) : Exposure :=
  let available := limit - totalPaid
  ⟨limit,available,min available (requested - sameDemandPaid)⟩

theorem exposureBounds (limit paid same requested : Nat) :
    (netExposure limit paid same requested).onDemand ≤ limit - paid ∧
    (netExposure limit paid same requested).onDemand ≤ requested - same :=
  ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

def Terms.exposureWithHistory [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (payDay : Nat)
    (exhausted : List (Receipt Key Party) → Except Issue Bool)
    (recipientCounts : Party → Bool := fun who => who == g.beneficiary)
    (presentationOrder : Option Nat := c.demandOrder q)
    (knownAt : Commencement.When := .endOfDay payDay) : Except Issue (Option Exposure) := do
  if payDay < q.presentedOn then throw .chronology
  if q.guarantee != g.id || q.fromParty != g.beneficiary || q.toParty != g.guarantor ||
      q.subject != g.subject || q.statedEvent != g.callEvent then return none
  if c.dischargedOn.any (· ≤ payDay) then return none
  let some dates ← c.presentationDates g q presentationOrder knownAt | return none
  let some w ← c.windowAt g (.forEvent dates.filed.day dates.filed.ordinal) | return none
  if q.presentedOn < w.first || w.last < q.presentedOn then return none
  if c.abuseFindings.any (fun r => r.guarantee = g.id && r.demand = q.id &&
      r.beneficiary = g.beneficiary && r.guarantor = g.guarantor && r.bindingOn ≤ payDay) then return none
  let facts := g.requiredFacts.map (c.satisfies q payDay)
  if facts.contains (some false) then return none
  match g.subject with
  | .money _ => pure ()
  | _ => if !c.ordinaryNoncashRules then throw .performanceNeedsAdaptation
  let entries := (c.receivedAt payDay).filter (fun r => r.guarantee = g.id && r.subject = g.subject &&
    r.guarantor = g.guarantor && recipientCounts r.beneficiary && w.first ≤ r.day && r.day ≤ payDay)
  let paid ← entries.filterM (fun r => if r.day != w.first then .ok true else
    (c.windowAt g (.forEvent r.day (c.paymentOrder r))).map Option.isSome)
  if paid.any (fun r => r.demand = q.id && r.day < q.presentedOn) then throw .chronology
  if ← exhausted paid then return none
  let total := paid.foldl (fun n r => n + r.quantity) 0
  let limit ← required .undeterminedQuantity (g.quantity.eval c.observed payDay)
  let same := paid.foldl (fun n r => if r.demand = q.id then n + r.quantity else n) 0
  let result := netExposure limit total same q.requested
  if 0 < result.onDemand && facts.contains none then throw .conditionEvidence
  return some result

def Terms.exposure [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (payDay : Nat) : Except Issue (Option Exposure) :=
  g.exposureWithHistory c q payDay fun paid => do
    for r in paid do
      if 0 < r.quantity && r.day < payDay then
        let thenLimit ← required .undeterminedQuantity (g.quantity.eval c.observed r.day)
        let thenPaid := paid.foldl (fun n e => if e.day ≤ r.day then n + e.quantity else n) 0
        if thenLimit ≤ thenPaid then return true
    return false

structure Transfer (Key : Type) where
  subject : Subject Key
  quantity : Nat
  deriving DecidableEq

def Terms.claim [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (payDay : Nat) :
    Except Issue (Option (Obligation Party (Transfer Key))) := do
  let some result ← g.exposure c q payDay | return none
  return Money.paymentDuty g.guarantor g.beneficiary (Transfer.mk g.subject) result.onDemand

/-- Связь с главой 3, § 1. Размер исполнения по независимой гарантии
считается по её собственному тексту даже при смене основания основного долга. -/
def Terms.instrument (g : Terms Key Party) (effective : Bool) : Security.Instrument Key :=
  {securedId := g.secured, method := .independentGuarantee, effective}

theorem separateBacking [DecidableEq Key] (g : Terms Key Party) (p : Security.Position Key Party)
    (sameDebt : p.id = g.secured) : (g.instrument true).backing p = .independentTerms := by
  simp [Terms.instrument, Security.Instrument.backing, Security.Instrument.recognizes, sameDebt]

/-- Два требования в одном деле. При недействительности займа расчёт
реституции и её срока приходит из § 1. Для требования к гаранту по-прежнему
используются предъявление и его собственные условия. -/
def withLoan [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (loan : Security.Installments Key Party) (status : Security.LoanStatus) (currency : Key)
    (c : Case Key Party) (q : Demand Key Party) (day : Nat) := do
  if g.secured != loan.id || g.principal != loan.debtor || g.beneficiary != loan.creditor ||
      g.subject != .money currency then throw Issue.differentInstrument
  let p := Security.loanPosition loan status c.calendar day
  let guarantee ← g.claim c q day
  return (p.basis, p.claim (Transfer.mk (.money currency)), guarantee)

/-- Источник количества для условия об уменьшении на стоимость принятой
поставки. В журнале главы 2 одна запись на каждое зачтённое исполнение. -/
def acceptedValue (sale : ReciprocalPerformance.Exchange Party Act)
    (journal : ReciprocalPerformance.Journal) (day : Nat) : Nat :=
  sale.value .provider (ReciprocalPerformance.supplied sale journal .provider day)

inductive SupplyMeasure where | advance | accepted | refunded | unearnedAdvance

/-- В этой поставке цена перечисляется авансом, а стоимость надлежаще
принятых единиц засчитывается в его отработку по согласованной цене.
Журнал возвратов относится к тому же авансу; дни вне полного журнала
оставляют сумму для плавающего условия неизвестной. -/
structure Supply (Key Party Act : Type) where
  contract : Key
  currency : Key
  sale : ReciprocalPerformance.Exchange Party Act
  journal : ReciprocalPerformance.Journal
  refunds : List RecipientPayment.AmountOnDay := []
  completeThrough : Nat

def Supply.amount (s : Supply Key Party Act) (measure : SupplyMeasure) (day : Nat) : Option Nat :=
  if s.completeThrough < day then none else
  let advance := ReciprocalPerformance.supplied s.sale s.journal .customer day
  let cost := acceptedValue s.sale s.journal day
  let refunds := Security.totalBy s.refunds day
  some (match measure with
    | .advance => advance | .accepted => cost | .refunded => refunds
    | .unearnedAdvance => advance - cost - refunds)

/-- Подстановка только тех показателей поставки, на которые ссылается
текст конкретной денежной гарантии. Остальные источники остаются в деле. -/
def Supply.caseFor [DecidableEq Key] [DecidableEq Party] (s : Supply Key Party Act)
    (g : Terms Key Party) (c : Case Key Party) (source : Key → Option SupplyMeasure) :
    Except Issue (Case Key Party) := do
  if g.secured != s.contract || g.principal != s.sale.provider || g.beneficiary != s.sale.customer ||
      g.subject != .money s.currency then throw Issue.differentInstrument
  let read := fun key day => match source key with
    | some measure => s.amount measure day
    | none => c.observed key day
  return {c with observed := read}

def Supply.claim [DecidableEq Key] [DecidableEq Party] (s : Supply Key Party Act)
    (g : Terms Key Party) (c : Case Key Party) (q : Demand Key Party) (payDay : Nat)
    (source : Key → Option SupplyMeasure) := do
  g.claim (← s.caseFor g c source) q payDay

theorem fixedClaimIndependent [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party)
    (c : Case Key Party) (q : Demand Key Party) (amount day : Nat) (newValues : Key → Nat → Option Nat) :
    ({g with quantity := .fixed amount}).claim {c with observed := newValues} q day =
      ({g with quantity := .fixed amount}).claim c q day := rfl

theorem reductionByAcceptance (s : Supply Key Party Act) (key : Key) (day initial : Nat)
    (complete : day ≤ s.completeThrough) :
    (Quantity.subtract (.fixed initial) (.observed key)).eval (fun _ => s.amount .accepted) day =
      some (initial - acceptedValue s.sale s.journal day) := by
  simp [Quantity.eval, Supply.amount, Nat.not_lt.mpr complete]

/-- Случай с установленными судом или толкованием условиями поручительства.
Для рублёвого долга применяется тот же расчёт по журналу, что и в §§ 6–12.
Идентификаторы и все три лица должны соответствовать исходной выдаче. -/
def suretyAmount [DecidableEq Key] [DecidableEq Party] (r : Review Key Party)
    (t : Surety.Terms Key Party) (debt : Surety.Debt Key Party) (day : Nat)
    (journal : List (Surety.Receipt Key)) (currency : Key)
    (read : Key → Nat → Option Nat := fun _ _ => none) : Except Issue Nat := do
  let .suretyRules d := r | throw .requiresIndependentRules
  if d.id != t.id || d.secured != some debt.id || d.principal != some debt.debtor ||
      !t.selects debt.id debt.debtor debt.creditor || d.beneficiary != some debt.creditor ||
      d.guarantor != some t.surety || d.subject != .money currency then throw .differentInstrument
  let actual ← (t.amount day [debt] journal).mapError Issue.suretyTerms
  if actual = 0 then return 0
  -- В данном прочтении документом ограничена совокупная выплата по
  -- поручительству. Если в нём нет самостоятельного денежного предела,
  -- используются установленные выше условия поручительства.
  let some rule := d.quantity | return actual
  let limit ← required .undeterminedQuantity (rule.eval read day)
  let paid := Surety.received journal day (fun receipt => receipt.under = some t.id)
  return min actual (limit - paid)

end Obligations.IndependentGuarantee
