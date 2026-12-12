import Obligations.GuaranteeIndependence
import Obligations.GuaranteeAssignment
import Obligations.GuaranteeCover

/-! Сарбаш, гл. 3, § 15, с. 178–180. Одно сообщение относится к одной
идентифицированной редакции предложения. Время внутри дня упорядочивает
предъявление, доставку и состоявшийся платёж. -/
namespace Obligations.IndependentGuarantee.Variation
open PerformanceTerm
abbrev Moment := Surety.Moment
variable {Key Party : Type}

def byTime (a b : Moment) : Bool := !b.before a

inductive Change (Key : Type) where
  | revoke | amount (value : Quantity Key) | expiry (last : Expiry)
  | callEvent (event : Key) | requiredFacts (facts : List Key) | setoff (permission : AssignedSetoff Key)
  | assignment (clause : AssignmentClause) | liabilityLimit (clause : LiabilityLimit)

def Change.apply (g : Terms Key Party) : Change Key → Option (Terms Key Party)
  | .revoke => none
  | .amount value => some {g with quantity := value}
  | .expiry last => some {g with validity := {g.validity with expiry := last}}
  | .callEvent event => some {g with callEvent := event}
  | .requiredFacts facts => some {g with requiredFacts := facts}
  | .setoff permission => some {g with assignedSetoff := permission}
  | .assignment clause => some {g with assignment := clause}
  | .liabilityLimit clause => some {g with liabilityLimit := clause}

def permits (scope : PowerScope) (g : Terms Key Party) (act : Change Key) : Bool :=
  match scope, act with
  | .revoke,.revoke | .changeAmount,.amount _ | .changeExpiry,.expiry _ |
    .changeCallEvent,.callEvent _ | .changeRequiredFacts,.requiredFacts _ | .changeSetoff,.setoff _ |
    .changeAssignment,.assignment _ | .changeLiabilityLimit,.liabilityLimit _ => true
  | .fixedUpTo cap,.amount (.fixed value) => value ≤ cap
  | .reduceFixed,.amount (.fixed value) => match g.quantity with
    | .fixed old => value ≤ old
    | _ => false
  | _,_ => false

structure Message (Key Party : Type) where
  guarantee : Key
  fromParty : Party
  toParty : Party
  made : Moment
  medium : Medium
  channel : Option Key := none
  /-- Происхождение волеизъявления и воспроизводимость его текста
  установлены применимым для данного способа правилами. -/
  authentic : Bool := true
  reliableText : Bool := true

private def conforms [DecidableEq Key] (rule : VariationForm Key) (m : Message Key Party) : Bool :=
  m.authentic && match rule with
    | .written => m.medium != .oral && m.reliableText
    | .specified medium key => m.medium = medium && m.channel = some key && (medium = .oral || m.reliableText)
    | .oral => m.medium = .oral

inductive Route where | reserved | joint deriving DecidableEq
inductive Reach (Key : Type) where
  | laterDemands | including (identified : List Key) | needsInterpretation
structure Notice (Key Party : Type) where
  id : Key
  change : Change Key
  message : Message Key Party
  route : Route := .reserved
  reach : Reach Key := .needsInterpretation

inductive Source where | beneficiary | principal deriving DecidableEq
structure Assent (Key Party : Type) where
  proposal : Key
  source : Source
  message : Message Key Party
  /-- Согласие охватывает именно этот текст, его содержание установлено. -/
  matchesProposal : Bool := true
  /-- Согласие прямо охватывает также платежи до его получения. -/
  coversEarlierPayments : Bool := false

inductive Event (Key Party : Type) where
  | notice (n : Notice Key Party)
  | assent (a : Assent Key Party)
  | assignment (deal : Cession.Deal Key Party)
  | ending (act : Release.Act Key Party)

structure Delivered (Key Party : Type) where
  /-- Установленная фактическая или юридическая доставка адресату. -/
  atTime : Moment
  event : Event Key Party

inductive Decision where
  | wrongParties | wrongForm | noPower | conditionFailed | awaitingBeneficiary | accepted
  | principalAccepted | noMatchingProposal | alreadyAccepted | ended
  | assignment (result : Cession.Finding)
  deriving DecidableEq

inductive Error where
  | cover (why : Cover.Issue)
  | release (why : Release.Issue)
  | source (error : Issue) | notIndependent | chronology | duplicateProposal | evidenceMissing
  | orderOfPayment | paymentRecord | principalTerms | collision | priorDemandScope | offsetTreatment
  | assignment (issue : Cession.Issue) | formerRecipient | repaymentRecord | repaymentAllocation
  deriving DecidableEq

structure Effective (Key : Type) where
  id : Key
  atTime : Moment
  change : Change Key
  reach : Reach Key

structure Approval (Key : Type) where
  id : Key
  atTime : Moment
  coversEarlierPayments : Bool

structure Pending (Key Party : Type) where
  notice : Notice Key Party
  delivered : Moment

structure State (Key Party : Type) where
  initial : Terms Key Party
  revisions : List (Effective Key) := []
  principalAssents : List (Approval Key) := []
  pending : List (Pending Key Party) := []
  proposalIds : List Key := []
  decisions : List (Moment × Decision) := []
  /-- Только совершившиеся полные переходы, в юридическом порядке. -/
  holders : List (Moment × Party) := []
  assignmentIds : List Key := []
  releases : Release.Book Key Party := {}

def State.holderAt (s : State Key Party) (t : Moment) : Party :=
  s.holders.foldl (fun holder (atTime,who) => if byTime atTime t then who else holder) s.initial.beneficiary

/-- Сохраняется порядок внешних изменений. Согласие принципала с одним
предложением не служит подтверждением остальных. -/
def State.external (s : State Key Party) (atTime : Moment) : Option (Terms Key Party) :=
  let current := s.revisions.foldl (fun current r => if byTime r.atTime atTime then
    current.bind (fun g => r.change.apply g) else current) (some s.initial)
  current.map (fun g => {g with beneficiary := s.holderAt atTime})

private def State.approved [DecidableEq Key] (s : State Key Party) (id : Key) (termsAt asOf : Moment) : Bool :=
  s.principalAssents.any (fun a =>
    a.id = id && byTime a.atTime asOf && (byTime a.atTime termsAt || a.coversEarlierPayments))

def State.internal [DecidableEq Key] (s : State Key Party) (termsAt asOf : Moment) : Option (Terms Key Party) :=
  (s.revisions.filter (fun r => byTime r.atTime termsAt && s.approved r.id termsAt asOf)).foldl
      (fun current r => current.bind (fun g => r.change.apply g)) (some s.initial)

theorem noPrincipalAssent [DecidableEq Key] (s : State Key Party) (t knowledge : Moment)
    (absent : s.principalAssents = []) : s.internal t knowledge = some s.initial := by
  have empty (xs : List (Effective Key)) : xs.filter (fun _ => false) = [] := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simpa [List.filter] using ih
  simp [State.internal,State.approved,absent,empty]

structure File (Key Party : Type) where
  original : Document Key Party
  identifiedBeneficiary : Option Party := none
  /-- В рассматриваемом деле гарантия выдана принципалу к этой отметке.
  Отправка гарантии и первые условия выплаты проверяются по делу § 13. -/
  givenToPrincipal : Option Moment := none
  caseData : Case Key Party
  events : List (Delivered Key Party) := []
  /-- Для внесённого в текст условия устанавливается его исполнение
  на момент заявления, например наличие вступившего в силу решения суда. -/
  condition : Key → Moment → Option Bool := fun _ _ => none
  /-- Порядок платежей нужен только на пограничном дне; даты из § 13
  уже находятся в каждой записи. -/
  withinDay : Receipt Key Party → Option Nat := fun _ => none
  /-- Юридически установленная форма исходной выдачи. Обе письменные
  разновидности, бумажная и электронная, допустимы при простой письменной форме. -/
  issueForm : VariationForm Key := .written
  mainHistory : Cession.MainHistory Key Party := {}
  /-- Для платежа прежнему бенефициару после уступки отдельно устанавливается
  его погашающий эффект, в частности с учётом уведомления по ст. 382 и 385. -/
  paidFormer : Receipt Key Party → Option Bool := fun _ => none

private def File.orderOf (f : File Key Party) (r : Receipt Key Party) : Option Nat :=
  (f.withinDay r).orElse fun _ => f.caseData.paymentOrder r

private def File.issueEvidence (f : File Key Party) : Case Key Party :=
  {f.caseData with handedToPrincipal := match f.givenToPrincipal,f.caseData.handedToPrincipal with
    | some a,some b => some (if a.before b then a else b)
    | one,other => one.orElse fun _ => other}

private def File.givenBy [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (g : Terms Key Party) (t : Moment) : Bool :=
  f.issueEvidence.handedToPrincipal.any (fun a => byTime a t) || f.caseData.issueHistory.any (fun h =>
    h.entries.any (fun e => e.document = g.id && e.verified && e.sender = g.guarantor &&
      e.recipient = g.principal && e.action = .handedOver && byTime e.atTime t))

def File.originalTerms [DecidableEq Party] (f : File Key Party) : Except Error (Terms Key Party) := do
  let .independent g ← (f.original.review f.identifiedBeneficiary).mapError Error.source | throw .notIndependent
  if f.givenToPrincipal.any (fun t => t.day < g.issued) then throw .chronology
  match f.issueForm with
  | .oral => throw (.source .writing)
  | .specified medium _ => if medium != f.original.writing.medium then throw (.source .writing)
  | .written => pure ()
  return g

def File.opening [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (q : Commencement.When) : Except Error (Option Opening) := do
  (f.issueEvidence.opening (← f.originalTerms) q).mapError Error.source

def File.securedCreditor [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (t : Moment) : Except Error Party := do
  let g ← f.originalTerms
  return (← (f.mainHistory.atTime g t).mapError Error.assignment).holder

/-- Основание, срок и остаток по основному требованию уже рассчитаны
по его собственным правилам на тот же момент для первоначальных сторон. -/
def File.securedClaim [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (right : Key) (duty : Option (Obligation Party Act)) (t : Moment) : Except Error (Option (Obligation Party Act)) := do
  let g ← f.originalTerms
  if right != g.secured then throw (.source .differentInstrument)
  let some original := duty | return none
  if original.debtor != g.principal || original.creditor != g.beneficiary then throw (.source .differentInstrument)
  let title ← (f.mainHistory.atTime g t).mapError Error.assignment
  return some {original with creditor := title.holder}

private def File.resolve [DecidableEq Key] (f : File Key Party) (g : Terms Key Party)
    (n : Notice Key Party) : Except Error Decision := do
  if n.route = .joint then
    return if conforms f.issueForm n.message then .awaitingBeneficiary else .wrongForm
  let needsEarlier := match n.reach with | .including (_ :: _) => true | _ => false
  let matching := g.reservedPowers.filter (fun p => permits p.scope g n.change &&
    (!needsEarlier || p.includesEarlierDemands))
  if matching.isEmpty then return .noPower
  let qualified := matching.filter (fun p => conforms (p.form.getD f.issueForm) n.message)
  if qualified.isEmpty then return .wrongForm
  let fact := fun (p : ReservedPower Key) =>
    p.condition.elim (some true) (fun k => f.condition k n.message.made)
  if qualified.any (fun p => !p.withAssent && fact p = some true) then return .accepted
  if qualified.any (fun p => !p.withAssent && (fact p).isNone) then throw .evidenceMissing
  if qualified.any (fun p => fact p = some true) then return .awaitingBeneficiary
  if qualified.any (fun p => (fact p).isNone) then throw .evidenceMissing
  return .conditionFailed

theorem unilateralRequiresPower [DecidableEq Key] (f : File Key Party) (g : Terms Key Party)
    (n : Notice Key Party) (unilateral : n.route = .reserved) (absent : g.reservedPowers = []) :
    f.resolve g n = .ok .noPower := by simp [File.resolve,unilateral,absent]; rfl

private def actualReceipts [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (g : Terms Key Party) (asOf : Nat) : List (Receipt Key Party) :=
  (f.caseData.receivedAt asOf).filter fun r =>
    r.guarantee = g.id && r.guarantor = g.guarantor &&
    r.subject = g.subject && r.quantity > 0 && r.day ≤ asOf

private def State.knownRecipient [DecidableEq Party] (s : State Key Party) (r : Receipt Key Party) : Bool :=
  r.beneficiary = s.initial.beneficiary || s.holders.any (fun h => h.1.day ≤ r.day && h.2 = r.beneficiary)

private def File.recipientCounts [DecidableEq Party] (f : File Key Party) (s : State Key Party)
    (r : Receipt Key Party) : Except Error Bool := do
  if !s.knownRecipient r then return false
  if (f.withinDay r).any (fun n => (f.caseData.paymentOrder r).any (· != n)) then throw .orderOfPayment
  if s.holders.any (fun h => h.1.day = r.day) && (f.orderOf r).isNone then throw .orderOfPayment
  let t : Moment := ⟨r.day,(f.orderOf r).getD 0⟩
  if s.holders.any (fun h => h.1 = t) then throw .collision
  if s.holderAt t = r.beneficiary then return true
  if r.beneficiary = s.initial.beneficiary || s.holders.any (fun h => h.1.before t && h.2 = r.beneficiary) then
    let some binds := f.paidFormer r | throw .formerRecipient
    return binds
  return false

private def File.paysSurvivingRight [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : State Key Party) (r : Receipt Key Party) : Except Error Bool := do
  if f.caseData.dischargedOn.any (· ≤ r.day) then return false
  if s.releases.ends.isEmpty then return true
  if s.releases.ends.any (fun e => e.atTime.day = r.day) && (f.orderOf r).isNone then throw .orderOfPayment
  let t : Moment := ⟨r.day,(f.orderOf r).getD 0⟩
  if s.releases.ends.any (fun e => e.atTime = t) then throw .collision
  if !s.releases.closed t then return true
  if s.releases.ends.any (fun e => byTime e.atTime t && !e.scope.savedDemands.contains r.demand) then return false
  let raw ← (f.caseData.filing r.guarantee r.demand (some (.atMoment t))).mapError Error.source
  let policy := s.initial.presentation
  let .assembled times ← (raw.inspect policy (.atMoment t)).mapError (fun e => Error.source (.presentation e)) | return false
  let .atTime filed ← (f.caseData.filedAt raw policy times (.atMoment t)).mapError Error.source | return false
  return !(← (s.releases.bars r.demand filed t).mapError Error.release)

private def File.cutAt [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : State Key Party) (g : Terms Key Party) (cut : Moment) (knownOn : Nat) (strict := false) :
    Except Error (List (Receipt Key Party)) := do
  let mut available := []
  for r in actualReceipts f g knownOn do
    if !s.knownRecipient r || cut.day < r.day then continue
    if r.day = cut.day then
      let some ordinal := f.orderOf r | throw .orderOfPayment
      if cut.withinDay < ordinal then continue
      if strict && ordinal = cut.withinDay then throw .collision
    if (← f.recipientCounts s r) && (← f.paysSurvivingRight s r) then
      if (← (f.issueEvidence.windowAt g (.forEvent r.day (f.orderOf r))).mapError Error.source).isSome then
        available := r :: available
  return available.reverse

private def insertOrdered {α : Type} (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if before x y then x :: y :: rest else y :: insertOrdered before x rest

/-- Полное исполнение проверяется по пределу, который действовал в момент
  конкретного платежа. Позднее увеличение не возрождает погашенную гарантию. -/
private def File.satisfaction [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : State Key Party) (entries : List (Receipt Key Party)) : Except Error (Option Commencement.Stamp) := do
  let days := (entries.map Receipt.day).eraseDups.foldr (insertOrdered (· < ·)) []
  let mut paid := 0
  for day in days do
    let batch := entries.filter (fun r => r.day = day && r.quantity > 0)
    if batch.isEmpty then continue
    let revised := s.revisions.any (fun r => r.atTime.day = day)
    if batch.any (fun r => (f.orderOf r).isNone) then
      if revised then throw .orderOfPayment
      let some g := s.external ⟨day,0⟩ | continue
      let some cap := g.quantity.eval f.caseData.observed day | throw (.source .undeterminedQuantity)
      paid := batch.foldl (fun n r => n + r.quantity) paid
      if cap ≤ paid then return some ⟨day,none⟩
    else
      let ordered := batch.foldr (insertOrdered (fun a b => (f.orderOf a).getD 0 < (f.orderOf b).getD 0)) []
      for r in ordered do
        let t : Moment := ⟨day,(f.orderOf r).getD 0⟩
        if s.revisions.any (fun rev => rev.atTime = t) then throw .collision
        let some g := s.external t | continue
        let some cap := g.quantity.eval f.caseData.observed day | throw (.source .undeterminedQuantity)
        paid := paid + r.quantity
        if cap ≤ paid then return some (.exact t)
  return none

private def File.exhaustion [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : State Key Party) (entries : List (Receipt Key Party)) : Except Error Bool := do
  return (← f.satisfaction s entries).isSome

private def File.canChange [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : State Key Party) (g : Terms Key Party) (time : Moment) : Except Error Bool := do
  if (← (f.issueEvidence.released g (.atMoment time)).mapError Error.source).isNone then return false
  if s.releases.closed time || f.caseData.dischargedOn.any (· ≤ time.day) then return false
  if let .dated last := g.validity.expiry then
    if (f.caseData.calendar.lastDay last) < time.day then return false
  else
    if (← (f.issueEvidence.windowAt g (.atMoment time)).mapError Error.source).any (fun w => w.last < time.day) then return false
  return !(← f.exhaustion s (← f.cutAt s g time time.day true))

private def State.note (s : State Key Party) (t : Moment) (d : Decision) :=
  {s with decisions := (t,d) :: s.decisions}

private def State.enact (s : State Key Party) (n : Notice Key Party) (t : Moment) :=
  ({s with revisions := s.revisions ++ [Effective.mk n.id t n.change n.reach]}).note t .accepted

private def File.changeStep [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (s : State Key Party)
    (t : Moment) (event : Sum (Notice Key Party) (Assent Key Party)) : Except Error (State Key Party) := do
  let original := s.initial
  let message := match event with | .inl n => n.message | .inr a => a.message
  if t.before message.made then throw .chronology
  if message.guarantee != original.id || !message.authentic then return s.note t .wrongParties
  match event with
  | .inl n =>
    if message.fromParty != original.guarantor || message.toParty != s.holderAt t then
      return s.note t .wrongParties
    if s.proposalIds.contains n.id then throw .duplicateProposal
    let s := {s with proposalIds := n.id :: s.proposalIds}
    let some g := s.external t | return s.note t .ended
    if !(← f.canChange s g t) then return s.note t .ended
    match ← f.resolve g n with
    | .accepted => return s.enact n t
    | .awaitingBeneficiary =>
      return ({s with pending := ⟨n,t⟩ :: s.pending}).note t .awaitingBeneficiary
    | other => return s.note t other
  | .inr a =>
    let signer := if a.source = .principal then original.principal else s.holderAt t
    if a.source = .beneficiary && s.holderAt message.made != signer then throw (.assignment .contestedEffect)
    if message.fromParty != signer || message.toParty != original.guarantor || !a.matchesProposal then
      return s.note t .wrongParties
    match a.source with
    | .beneficiary =>
      let some p := s.pending.find? (fun p => p.notice.id = a.proposal) | return s.note t .noMatchingProposal
      if message.made.before p.delivered then return s.note t .noMatchingProposal
      if p.notice.message.toParty != signer then throw (.assignment .pendingProposal)
      if p.notice.route = .joint && !conforms f.issueForm message then return s.note t .wrongForm
      let some g := s.external t | return s.note t .ended
      if !(← f.canChange s g t) then return s.note t .ended
      let remaining := s.pending.filter (fun item => item.notice.id != a.proposal)
      let s := {s with pending := remaining}
      match ← f.resolve g p.notice with
      | .accepted | .awaitingBeneficiary => return s.enact p.notice t
      | other => return s.note t other
    | .principal =>
      let some r := s.revisions.find? (fun r => r.id = a.proposal) | return s.note t .noMatchingProposal
      if !r.atTime.before message.made then return s.note t .noMatchingProposal
      if s.principalAssents.any (fun prior => prior.id = a.proposal &&
          (!a.coversEarlierPayments || prior.coversEarlierPayments)) then return s.note t .alreadyAccepted
      return ({s with principalAssents := Approval.mk a.proposal t a.coversEarlierPayments :: s.principalAssents}).note t .principalAccepted

private def File.step [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (s : State Key Party)
    (delivery : Delivered Key Party) : Except Error (State Key Party) := do
  let t := delivery.atTime
  match delivery.event with
  | .ending act =>
    if (← (f.issueEvidence.released s.initial (.atMoment t)).mapError Error.source).isNone then return s
    let next ← (s.releases.apply s.initial.id s.initial.guarantor s.holderAt s.initial.returnRequired t act).mapError Error.release
    return {s with releases := next}
  | .notice n => f.changeStep s t (.inl n)
  | .assent a => f.changeStep s t (.inr a)
  | .assignment d =>
    if d.instrument != s.initial.id then return s.note t (.assignment .differentInstrument)
    if s.assignmentIds.contains d.id then throw .duplicateProposal
    let s := {s with assignmentIds := d.id :: s.assignmentIds}
    if (← (f.issueEvidence.released s.initial (.atMoment t)).mapError Error.source).isNone then throw .chronology
    let some g := s.external t | throw (.assignment .accruedRight)
    let result ← (d.assess s.initial g.assignment (s.holderAt t) f.mainHistory t).mapError Error.assignment
    if result != .transferred then return s.note t (.assignment result)
    if (← (f.issueEvidence.opening g (.atMoment t)).mapError Error.source).isNone then throw (.assignment .futureRight)
    if !(← f.canChange s g t) then
      if f.caseData.dischargedOn.any (· ≤ t.day) || (← f.exhaustion s (← f.cutAt s g t t.day true)) then
        return s.note t .ended
      if s.releases.closed t && !s.releases.ends.any (fun e => !e.scope.savedDemands.isEmpty) then return s.note t .ended
      throw (.assignment .accruedRight)
    return ({s with holders := s.holders ++ [(t,d.toParty)]}).note t (.assignment .transferred)

def File.stateAt [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (atTime : Moment) : Except Error (State Key Party) := do
  let mut s : State Key Party := {initial := ← f.originalTerms}
  let mut previous : Option Moment := none
  for entry in f.events do
    if byTime entry.atTime atTime then
      if previous.any (fun time => !time.before entry.atTime) then throw .chronology
      s ← f.step s entry
      previous := some entry.atTime
  return s

/-- Исполненное по самой гарантии, в том числе прежнему управомоченному
лицу и зачётом. Используется также при прямо установленном общем пределе. -/
def File.principalPaid [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (atTime : Moment) :
    Except Error Nat := do
  let s ← f.stateAt atTime
  let paid ← f.cutAt s s.initial atTime atTime.day
  return paid.foldl (fun n r => n + r.quantity) 0

/-- Дата действительного полного исполнения по учтённым выплатам. Для
подневной истории неизвестное время внутри дня сохраняется неизвестным. -/
def File.satisfiedAt [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (s : State Key Party)
    (asOf : Moment) : Except Error (Option Commencement.Stamp) := do
  f.satisfaction s (← f.cutAt s s.initial asOf asOf.day)

def File.windowOf [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (g : Terms Key Party)
    (asOf : Moment) := (f.issueEvidence.windowAt g (.atMoment asOf)).mapError Error.source

structure Presented (Key Party : Type) where
  demand : Demand Key Party
  withinDay : Nat

def Presented.time (p : Presented Key Party) : Moment := ⟨p.demand.presentedOn,p.withinDay⟩

private def State.forDemand [DecidableEq Key] (s : State Key Party) (p : Presented Key Party)
    (valueAt knownAt : Moment) (forPrincipal : Bool) : Except Error (Option (Terms Key Party)) := do
  let mut terms := some s.initial
  for r in s.revisions do
    if byTime r.atTime valueAt && (!forPrincipal || s.approved r.id valueAt knownAt) then
      -- Условие будущей уступки проверяется на момент самой уступки.
      if let .assignment _ := r.change then continue
      -- Собственная ответственность банка не меняет основной долг.
      if let .liabilityLimit _ := r.change then continue
      if r.atTime = p.time then throw .collision
      let applies ← if r.atTime.before p.time then pure true else match r.reach with
        | .laterDemands => pure false
        | .including ids => pure (ids.contains p.demand.id)
        | .needsInterpretation => throw .priorDemandScope
      if applies then terms := terms.bind (fun g => r.change.apply g)
  return terms.map (fun g => {g with beneficiary := s.holderAt p.time})

private def amountOn [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party) (c : Case Key Party)
    (p : Presented Key Party) (time : Moment) (paid : List (Receipt Key Party)) : Except Error Nat := do
  let ledger := {c with receipts := paid, offsets := []}
  -- Список уже содержит только исполнения, погашающие эту гарантию,
  -- в том числе действительные платежи предыдущему бенефициару.
  let view ← (g.exposureWithHistory ledger p.demand time.day (fun _ => .ok false) (fun _ => true)
    (some p.withinDay) (.atMoment time)).mapError Error.source
  return view.elim 0 Exposure.onDemand

/-- Даты предъявления и доставки получаются из самих отправлений.
Действующая для данного предъявления редакция гарантии и бенефициар
определяются по тому же делу об изменениях и уступках. -/
def File.filingStatus [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (id : Key)
    (asOf : Moment) : Except Error (Presentation.Assessment Key) := do
  let raw ← (f.caseData.filing f.original.id id (some (.atMoment asOf))).mapError Error.source
  let initial ← f.originalTerms
  let record ← (raw.inspect initial.presentation (.atMoment asOf)).mapError (fun e => .source (.presentation e))
  match record with
  | .notSent => return .notSent
  | .defective why => return .defective why
  | .assembled times =>
    let s ← f.stateAt asOf
    let filed ← (f.caseData.filedAt raw initial.presentation times (.atMoment asOf)).mapError Error.source
    let terms ← match filed with
      | .atTime t => do
        if s.holders.any (fun h => h.1 = t) then throw .collision
        s.forDemand ⟨raw.demandAt t,t.withinDay⟩ asOf asOf false
      | _ => pure (s.external asOf)
    let some g := terms | return .outsidePeriod
    let evaluate := fun (terms : Terms Key Party) =>
      (terms.assessPresentation f.issueEvidence raw record (.atMoment asOf)).mapError Error.source
    if let .atTime t := filed then
      if t.before raw.main.sent && s.holders.any (fun h => h.1 = raw.main.sent) then throw .collision
      if t.before raw.main.sent && raw.main.fromParty != s.holderAt raw.main.sent then
        throw (.source (.presentation .holderDuringTransit))
      if raw.main.sent.before t && raw.main.fromParty = s.holderAt raw.main.sent &&
          raw.main.fromParty != s.holderAt t then
        -- Уступка состоялась в пути. Если от полномочия отправителя зависит
        -- исход, нужны сведения о судьбе его заявления при переходе права.
        let hypothetical ← evaluate {g with beneficiary := raw.main.fromParty}
        match hypothetical with
        | .complete .. | .inTransit .. | .receiptUnproved .. => throw (.source (.presentation .holderDuringTransit))
        | _ => return hypothetical
    evaluate g

inductive RefusalReason (Key : Type) where
  | nonconforming (defect : Presentation.Defect Key)
  | expired | failedCondition (condition : Key)
  deriving DecidableEq

/-- Гарантийный случай по применимой к предъявлению редакции. Пока
порядок событий существенен и не установлен, результат остаётся открытым. -/
def File.callEventFor [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (raw : Presentation.Filing Key Party) (asOf : Moment) : Except Error (Option Key) := do
  let s ← f.stateAt asOf
  if !s.revisions.any (fun r => match r.change with | .callEvent _ | .revoke => true | _ => false) then
    return some s.initial.callEvent
  let .assembled times ← (raw.inspect s.initial.presentation (.atMoment asOf)).mapError
    (fun e => Error.source (.presentation e)) | return none
  let .atTime t ← (f.caseData.filedAt raw s.initial.presentation times (.atMoment asOf)).mapError Error.source | return none
  let terms ← s.forDemand ⟨raw.demandAt t,t.withinDay⟩ asOf asOf false
  return terms.map Terms.callEvent

/-- Установленные основания по п. 1 ст. 376. Известные дефекты формы
и приложений проверяются по каждому требованию гарантии. Досрочное предъявление
и отзыв гарантии не свидетельствуют об истечении её срока. -/
def File.refusalReasons [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (raw : Presentation.Filing Key Party) (formal : Presentation.Assessment Key) (asOf : Moment) :
    Except Error (List (RefusalReason Key)) := do
  if let .defective why := formal then
    let g ← f.originalTerms
    return ((why :: raw.knownDefects g.presentation (.atMoment asOf)).eraseDups.map .nonconforming)
  let s ← f.stateAt asOf
  let termsAt := fun t => s.forDemand ⟨raw.demandAt t,t.withinDay⟩ asOf asOf false
  match formal with
  | .outsidePeriod =>
    let .assembled times ← (raw.inspect s.initial.presentation (.atMoment asOf)).mapError
      (fun e => Error.source (.presentation e)) | return []
    let .atTime t ← (f.caseData.filedAt raw s.initial.presentation times (.atMoment asOf)).mapError Error.source | return []
    let some g ← termsAt t | return []
    let some w ← (f.issueEvidence.windowAt g (.atMoment t)).mapError Error.source | return []
    return if g.presentation.withinDeadline w.last t then [] else [.expired]
  | .complete t _ =>
    let some g ← termsAt t | return []
    return (g.requiredFacts.filter (fun k => f.caseData.satisfies (raw.demandAt t) asOf.day k = some false)).map
      RefusalReason.failedCondition
  | _ => return []

private def File.checkTransit [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (s : State Key Party) (p : Presented Key Party) (asOf : Moment) : Except Error Unit := do
  if f.caseData.filings.isSome && !s.holders.isEmpty && p.demand.fromParty != s.holderAt p.time then
    let _ ← f.filingStatus p.demand.id asOf

/-- Предшествующее предъявление сохраняет установленный для него режим.
Все выплаты по инструменту и состоявшиеся зачёты расходуют общий предел.
При неопределённом действии изменения на ранее заявленное требование
требуется толкование текста. -/
def File.claim [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Presented Key Party)
    (atTime : Moment) : Except Error (Option (Obligation Party (Transfer Key))) := do
  if atTime.before p.time then return none
  if (f.caseData.demandOrder p.demand).any (· != p.withinDay) then throw .chronology
  if p.demand.guarantee != f.original.id then return none
  if (← f.opening (.atMoment p.time)).isNone then return none
  let s ← f.stateAt atTime
  if ← (s.releases.bars p.demand.id p.time atTime).mapError Error.release then return none
  if s.holders.any (fun h => h.1 = p.time) then throw .collision
  f.checkTransit s p atTime
  if p.demand.guarantee != s.initial.id || p.demand.fromParty != s.holderAt p.time ||
      p.demand.toParty != s.initial.guarantor || p.demand.subject != s.initial.subject then return none
  let some g ← s.forDemand p atTime atTime false | return none
  if (← (f.issueEvidence.presentationDates g p.demand (some p.withinDay) (.atMoment atTime)).mapError Error.source).isNone then
    return none
  let paid ← f.cutAt s g atTime atTime.day
  for r in paid do
    if r.demand = p.demand.id then
      if r.day < p.time.day then throw .chronology
      if r.day = p.time.day then
        let some order := f.orderOf r | throw .orderOfPayment
        if order = p.withinDay then throw .collision
        if order < p.withinDay then throw .chronology
  if ← f.exhaustion s paid then return none
  return Money.paymentDuty g.guarantor (s.holderAt atTime) (Transfer.mk g.subject)
    (← amountOn g {f.issueEvidence with paymentOrder := f.orderOf} p atTime paid)

def File.claimFiling [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (id : Key)
    (asOf : Moment) : Except Error (Option (Obligation Party (Transfer Key))) := do
  match ← f.filingStatus id asOf with
  | .complete t _ =>
    let raw ← (f.caseData.filing f.original.id id (some (.atMoment asOf))).mapError Error.source
    f.claim ⟨raw.demandAt t,t.withinDay⟩ asOf
  | .receiptUnproved _ => throw (.source (.presentation .delivery))
  | _ => return none

theorem principalAssentLeavesExternal (s : State Key Party) (approvals : List (Approval Key)) (t : Moment) :
    ({s with principalAssents := approvals}).external t = s.external t := rfl

/-- Самостоятельное согласие принципала именно на уже идентифицированный
платёж по ст. 379. Предел относится ко всему указанному платежу. -/
structure PaymentPermission (Key Party : Type) where
  guarantee : Key
  demand : Key
  guarantor : Party
  principal : Party
  paidAt : Moment
  givenAt : Moment
  limit : Nat

inductive Reimburser where | principal | surety deriving DecidableEq

structure Reimbursement (Key : Type) where
  atTime : Moment
  payer : Reimburser
  demand : Option Key
  amount : Nat
  deriving DecidableEq

structure Recourse (Key Party : Type) where
  demands : List (Presented Key Party)
  permissions : List (PaymentPermission Key Party) := []
  /-- Суммы, фактически возвращённые принципалом гаранту именно по данному
  делу о возмещении. Даты зачисления установлены. -/
  repaid : List (Moment × Nat) := []
  /-- Если в деле есть зачёт, отдельно установлено, даёт ли он основание
  для возмещения как исполнение гаранта в этих внутренних отношениях. -/
  offsetCompensable : OffsetCredit Key Party → Option Bool := fun _ => none
  /-- Подробная выписка по этой гарантии. Ключ обозначает одну проводку,
  в том числе часть платежа с установленным назначением. -/
  credits : Option (List (Key × Reimbursement Key)) := none
  cover : Cover.Account Key Party := {}

/-- В обоих форматах один и тот же возврат входит в расчёт один раз.
При наличии старого журнала суммы от принципала сверяются на каждую отметку. -/
def Recourse.returnsThrough [DecidableEq Key] (m : Recourse Key Party) (asOf : Moment) :
    Except Error (List (Reimbursement Key)) := do
  let old := m.repaid.filter (fun x => byTime x.1 asOf)
  let some book := m.credits | return old.map fun (t,n) => ⟨t,.principal,none,n⟩
  let mut posted : List (Key × Reimbursement Key) := []
  for (id,row) in book do
    if byTime row.atTime asOf then
      if let some prev := posted.lookup id then
        if prev != row then throw .repaymentRecord
      else posted := (id,row) :: posted
  let rows := posted.reverse.map Prod.snd
  if !m.repaid.isEmpty then
    let direct := rows.filter (fun r => r.payer == .principal)
    for t in old.map Prod.fst ++ direct.map Reimbursement.atTime do
      let a := old.foldl (fun n x => if x.1 = t then n + x.2 else n) 0
      let b := direct.foldl (fun n x => if x.atTime = t then n + x.amount else n) 0
      if a != b then throw .repaymentRecord
  return rows

structure RecoveryLine (Key : Type) where
  atTime : Moment
  demand : Key
  paid : Nat
  reimbursable : Nat

/-- Сколько капитала возвращено в пределах фактических возмещаемых выплат.
Сначала резервируем выплаты под переводы с назначением. Для каждого перевода
берём самые поздние из доступных к его дате выплат, сохраняя ранние для более
ранних возвратов. Остаток без назначения учитывается только в общей сумме. -/
def creditedCapital [DecidableEq Key] (newestFirst : List (RecoveryLine Key))
    (returns : List (Reimbursement Key)) : Except Error Nat := do
  let (named, unnamed) := returns.partition (fun r => r.demand.isSome)
  let mut available := newestFirst
  let mut total := 0
  for r in named ++ unnamed do
    let mut left := r.amount
    let mut next := []
    for line in available do
      let eligible := byTime line.atTime r.atTime && r.demand.all (· == line.demand)
      let used := if eligible then min left line.reimbursable else 0
      left := left - used
      if used < line.reimbursable then
        next := {line with reimbursable := line.reimbursable - used} :: next
    if left != 0 then throw .repaymentAllocation
    available := next.reverse
    total := total + r.amount
  return total

structure Recovery (Party Key : Type) where
  regular : Nat
  bySeparatePermission : Nat
  repaid : Nat
  onPrincipal : Option (Obligation Party (Transfer Key))
  outlays : List (RecoveryLine Key) := []
  returns : List (Reimbursement Key) := []
  /-- Покрытие отклонений от условий по соглашению о выдаче гарантии. -/
  byAgreement : Nat := 0
  /-- Отдельный расчёт по фактически оплаченной ответственности гаранта. -/
  ownLiability : Cover.LiabilityBalance := {}

structure Outlay (Key Party : Type) where
  atTime : Moment
  receipt : Receipt Key Party
  compensable : Bool

def insertOutlay (item : Outlay Key Party) : List (Outlay Key Party) → List (Outlay Key Party)
  | [] => [item]
  | head :: tail => if item.atTime.before head.atTime then item :: head :: tail
    else head :: insertOutlay item tail

def File.outlays [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (s : State Key Party)
    (m : Recourse Key Party) (asOf : Moment) : Except Error (List (Outlay Key Party)) := do
  let g := s.initial
  let cash := f.caseData.receipts.map (fun r => (r, some true))
  let offsets := (f.caseData.offsets.filter (fun e => e.mark.knownOn ≤ asOf.day)).map
    (fun e => (e.receipt,m.offsetCompensable e))
  let mut ordered := []
  for (r,compensable) in cash ++ offsets do
    if r.guarantee = g.id && r.guarantor = g.guarantor && s.knownRecipient r &&
        r.subject = g.subject && r.quantity > 0 && r.day ≤ asOf.day then
      let order ← match f.orderOf r with
        | some n => pure n
        | none =>
          if r.day = asOf.day || s.revisions.any (fun v => v.atTime.day = r.day) ||
              m.demands.any (fun p => p.demand.presentedOn = r.day) ||
              s.principalAssents.any (fun a => a.atTime.day = r.day) ||
              m.cover.agreement.any (fun a => a.effectiveAt.day = r.day && a.effectiveAt.withinDay > 0 &&
                a.applies g a.effectiveAt) ||
              m.permissions.any (fun a => a.guarantee = g.id && a.demand = r.demand &&
                a.guarantor = g.guarantor && a.principal = g.principal && a.paidAt.day = r.day &&
                byTime a.givenAt asOf) then throw .orderOfPayment
          pure 0
      let t := Surety.Moment.mk r.day order
      if byTime t asOf then
        if !(← f.recipientCounts s r) then continue
        if ordered.any (fun entry => entry.atTime = t) then throw .collision
        let some eligible := compensable | throw .offsetTreatment
        ordered := insertOutlay ⟨t,r,eligible⟩ ordered
  return ordered

/-- Основание расчёта одной выплаты. Отсутствие пары сумм означает,
что сравнение не проводилось (например, после освобождения банка). -/
structure PaymentBasis (Key Party : Type) where
  atTime : Moment
  receipt : Receipt Key Party
  presented : Presented Key Party
  externalTerms : Option (Terms Key Party)
  principalTerms : Option (Terms Key Party)
  limits : Option (Nat × Nat)
  compensable : Bool
  rules : Cover.Rules
  permission : Nat

def PaymentBasis.conforming (b : PaymentBasis Key Party) : Nat :=
  match b.limits with
  | none => 0
  | some (due,backed) => min b.receipt.quantity (min due backed)

def PaymentBasis.parts (b : PaymentBasis Key Party) : Cover.Parts :=
  if b.compensable then b.rules.performance b.receipt.quantity b.conforming b.permission
  else ⟨0,0,0⟩

def PaymentBasis.line (b : PaymentBasis Key Party) : RecoveryLine Key :=
  let p := b.parts
  ⟨b.atTime,b.receipt.demand,b.receipt.quantity,p.proper + p.byAgreement + p.byConsent⟩

structure RecoveryTrace (Key Party : Type) where
  state : State Key Party
  payments : List (PaymentBasis Key Party)
  returned : Nat
  credits : List (Reimbursement Key)
  liability : Cover.LiabilityBalance

def RecoveryTrace.result (tr : RecoveryTrace Key Party) : Recovery Party Key :=
  let base := tr.state.initial
  let totals := tr.payments.foldl (fun (t : Cover.Parts) b =>
    let p := b.parts
    Cover.Parts.mk (t.proper + p.proper) (t.byAgreement + p.byAgreement)
      (t.byConsent + p.byConsent)) ⟨0,0,0⟩
  let due := totals.proper + totals.byAgreement + totals.byConsent - tr.returned
  ⟨totals.proper,totals.byConsent,tr.returned,
    Money.paymentDuty base.principal base.guarantor (Transfer.mk base.subject) (due + tr.liability.due),
    tr.payments.map PaymentBasis.line,tr.credits,totals.byAgreement,tr.liability⟩

/-- Проверенные основания и проводки перед распределением возвратов.
Выплаты идут от поздних к ранним. -/
structure RecoveryPlan (Key Party : Type) where
  state : State Key Party
  payments : List (PaymentBasis Key Party)
  credits : List (Reimbursement Key)
  liability : Cover.LiabilityBalance

def File.prepareRecovery [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (m : Recourse Key Party) (asOf : Moment) (includeOwnLiability : Bool) : Except Error (RecoveryPlan Key Party) := do
  let s ← f.stateAt asOf
  let base := s.initial
  let .money cash := base.subject | throw .principalTerms
  let entries ← f.outlays s m asOf
  let c := {f.issueEvidence with paymentOrder := f.orderOf}
  let mut allPrior := []
  let mut internalPrior := []
  let mut payments : List (PaymentBasis Key Party) := []
  for e in entries do
    let r := e.receipt
    let [p] := m.demands.filter (fun candidate => candidate.demand.id = r.demand &&
      candidate.demand.guarantee = base.id) | throw .paymentRecord
    if (c.demandOrder p.demand).any (· != p.withinDay) then throw .chronology
    if e.atTime.before p.time then throw .chronology
    if e.atTime = p.time then throw .collision
    if s.holders.any (fun h => h.1 = p.time) then throw .collision
    f.checkTransit s p e.atTime
    let entitled ← s.forDemand p e.atTime asOf false
    let bound ← s.forDemand p e.atTime asOf true
    let mut limits := none
    if let some outward := entitled then
      if let some inward := bound then
        if !(← (s.releases.bars p.demand.id p.time e.atTime).mapError Error.release) && !(← f.exhaustion s allPrior) then
          let due ← amountOn outward c p e.atTime allPrior
          let backed ← amountOn inward c p e.atTime internalPrior
          limits := some (due,backed)
          if e.compensable && min r.quantity (min due backed) < min due r.quantity && s.revisions.any (fun revision =>
            byTime revision.atTime e.atTime && !f.givenBy base revision.atTime) then
            throw .principalTerms
    let specific := m.permissions.foldl (fun n a =>
      if a.guarantee = base.id && a.demand = r.demand && a.guarantor = base.guarantor &&
        a.principal = base.principal && a.paidAt = e.atTime && byTime a.givenAt asOf
      then max n a.limit else n) 0
    let basis : PaymentBasis Key Party := ⟨e.atTime,r,p,entitled,bound,limits,e.compensable,
      m.cover.rulesAt base e.atTime,specific⟩
    payments := basis :: payments
    internalPrior := {r with quantity := basis.conforming} :: internalPrior
    if (← f.paysSurvivingRight s r) && (← (c.windowAt base (.forEvent r.day (f.orderOf r))).mapError Error.source).isSome then
      allPrior := r :: allPrior
  let credits ← m.returnsThrough asOf
  if let some capital := m.credits then
    if m.cover.refunds.any (fun x => x.2.amount > 0 && byTime x.2.atTime asOf && capital.any
        (fun y => x.1 = y.1 && y.2.amount > 0 && byTime y.2.atTime asOf)) then throw .repaymentRecord
  let liability ← if includeOwnLiability then (m.cover.liability base cash asOf).mapError Error.cover else pure {}
  return ⟨s,payments,credits,liability⟩

def RecoveryPlan.finish [DecidableEq Key] (p : RecoveryPlan Key Party) :
    Except Error (RecoveryTrace Key Party) := do
  let returned ← creditedCapital (p.payments.map PaymentBasis.line) p.credits
  return ⟨p.state,p.payments.reverse,returned,p.credits,p.liability⟩

/-- Расчёт по фактическим выплатам, в одной валюте с учётом соглашения
о выдаче и согласия на отдельные выплаты. Для каждой выплаты сравниваются внешние условия и условия,
связывающие принципала. Во внутреннем лимите учитываются лишь суммы,
приходящиеся на исполнение по принятым им условиям. -/
def File.recoveryTrace [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (m : Recourse Key Party) (asOf : Moment) (includeOwnLiability : Bool) : Except Error (RecoveryTrace Key Party) :=
  f.prepareRecovery m asOf includeOwnLiability >>= RecoveryPlan.finish

/-- Покрытие платежей по самой гарантии. Для оценки потерь по ст. 375.1
принадлежность спорной выплаты процентов за просрочку выяснять не требуется. -/
def File.performanceRecovery [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (m : Recourse Key Party) (asOf : Moment) : Except Error (Recovery Party Key) :=
  (f.recoveryTrace m asOf false).map RecoveryTrace.result

/-- Всё, что причитается банку от принципала по ст. 379. -/
def File.recovery [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (m : Recourse Key Party) (asOf : Moment) : Except Error (Recovery Party Key) :=
  (f.recoveryTrace m asOf true).map RecoveryTrace.result

end Obligations.IndependentGuarantee.Variation
