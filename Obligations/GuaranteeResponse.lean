import Obligations.GuaranteeReview

/-! Сарбаш, гл. 3, § 21, с. 188–192. Отказ, временное
приостановление, уведомление сторон и ответственность гаранта. -/
namespace Obligations.IndependentGuarantee.GuaranteeResponse
open Variation Presentation

variable {Key Party : Type}

inductive Suspicion (Key : Type) where
  | unreliableAnnex (packet position : Nat)
  | eventAbsent (event : Key)
  | invalidObligation (contract : Key)
  | acceptedWithoutObjections (contract : Key)
  | other (reason : Key)
  deriving DecidableEq

structure Evidence (Key : Type) where
  reason : Suspicion Key
  /-- Когда сведения стали доступны банку. Оценка разумности относится
  к их совокупности на момент решения, независимо от дальнейшего исхода. -/
  available : Option Moment
  reasonable : Option Bool

inductive Duration where
  | days (count : Nat)
  /-- Первый момент, когда объявленная приостановка больше не действует. -/
  | until (resumesAt : Moment)
  deriving DecidableEq

def Duration.endAt (d : Duration) (start : Moment) : Moment :=
  match d with
  | .days 0 => start
  | .days n => ⟨start.day + n + 1,0⟩
  | .until t => t

structure Hold (Key : Type) where
  start : Moment
  duration : Duration
  grounds : List (Evidence Key)
  lifted : Option Moment := none
  /-- При спорном начале или объявлении чрезмерного срока может быть
  отдельно установлен эффект решения внутри допустимого периода. -/
  disputedEffect : Option Bool := none

inductive Verdict where | justified | unjustified | undetermined deriving DecidableEq

inductive Issue where
  | review (why : Examination.Issue) | caseData (why : Variation.Error)
  | delivery (why : Presentation.Issue) | wrongCase | beforeReceipt | chronology
  | addresseeUncertain | inconsistentLoss | lossUnproved | causalLink | holdUnresolved
  deriving DecidableEq

inductive Explanation (Key : Type) where
  | statutory (why : RefusalReason Key)
  | suspicion (why : Suspicion Key)
  | other (reason : Key)
  deriving DecidableEq

inductive Contents (Key : Type) where
  | refusal (why : List (Explanation Key))
  | suspension (why : List (Suspicion Key)) (term : Option Duration)
  deriving DecidableEq

/-- Доставка уже установлена с учётом применимых правил о сообщениях. -/
structure Message (Key Party : Type) where
  guarantee : Key
  demand : Key
  sender : Party
  recipient : Party
  decisionAt : Moment
  delivered : Moment
  contents : Contents Key

/-- Одно предъявление и один непрерывный период приостановления. -/
structure Proceedings (Key Party : Type) where
  guarantee : Key
  demand : Key
  decisions : List (Examination.Entry Key Party) := []
  hold : Option (Hold Key) := none
  messages : List (Message Key Party) := []

private def original [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party) :
    Except Issue (Terms Key Party) := do
  let g ← f.originalTerms.mapError Issue.caseData
  if g.id != p.guarantee then throw .wrongCase
  return g

private def observed [DecidableEq Key] [DecidableEq Party] (p : Proceedings Key Party)
    (bank : Party) (asOf : Moment) :=
  p.messages.filter (fun m => m.guarantee = p.guarantee && m.demand = p.demand &&
    m.sender = bank && byTime m.delivered asOf)

private def decisions [DecidableEq Key] [DecidableEq Party] (p : Proceedings Key Party) (bank : Party)
    (asOf : Moment) : Except Issue (List (Examination.Entry Key Party)) := do
  let mut result := p.decisions.filter fun e => e.guarantee = p.guarantee && e.demand = p.demand &&
    e.guarantor = bank && byTime e.atTime asOf
  for m in observed p bank asOf do
    if m.delivered.before m.decisionAt then throw .chronology
    if let .refusal _ := m.contents then
      result := ⟨p.guarantee,p.demand,bank,m.decisionAt,.declined⟩ :: result
  return result

private def plausible [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (g : Terms Key Party) (raw : Filing Key Party)
    (start : Moment) (e : Evidence Key) : Except Issue Verdict := do
  if e.reasonable = some false || e.available.any start.before then return .unjustified
  match e.reason with
  | .other _ => return .unjustified
  | .eventAbsent key =>
    let some event ← (f.callEventFor raw start).mapError Issue.caseData | return .undetermined
    if key != event then return .unjustified
  | .invalidObligation id | .acceptedWithoutObjections id => if id != g.secured then return .unjustified
  | .unreliableAnnex n index =>
    let some packet := (raw.main :: raw.additions)[n]? | return .unjustified
    if !raw.related packet then return .unjustified
    match ← (packet.arrival (.atMoment start)).mapError Issue.delivery with
    | .waiting => return .unjustified
    | .unknown => return .undetermined
    | .atTime _ => pure ()
    if packet.annexes[index]?.isNone then return if packet.inventoryKnown then .unjustified else .undetermined
  if e.available.isNone then return .undetermined
  return if e.reasonable = some true then .justified else .undetermined

def Hold.cap (h : Hold Key) : Moment := ⟨h.start.day+8,0⟩

structure Suspension (Key : Type) where
  act : Hold Key
  grounds : Verdict
  /-- Обычный срок рассмотрения и допустимая часть объявленного срока
  оцениваются отдельно от наличия разумных оснований. -/
  withinReview : Bool
  statedEnd : Moment
  actualEnd : Moment

def Suspension.inForce (s : Suspension Key) (t : Moment) : Bool :=
  byTime s.act.start t && t.before s.actualEnd

def Suspension.authority (s : Suspension Key) (t : Moment) : Verdict :=
  if !s.inForce t || !t.before s.act.cap || s.grounds = .unjustified then .unjustified
  else if !s.withinReview || s.act.cap.before s.statedEnd then
    match s.act.disputedEffect with
    | some false => .unjustified
    | some true => s.grounds
    | none => .undetermined
  else s.grounds

theorem noHoldBeyondSevenDays (s : Suspension Key) (t : Moment) (ended : t.before s.act.cap = false) :
    s.authority t = .unjustified := by simp [Suspension.authority,ended]

def suspensionAt [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (p : Proceedings Key Party) (asOf : Moment) : Except Issue (Option (Suspension Key)) := do
  let g ← original f p
  let some h := p.hold | return none
  if asOf.before h.start then return none
  let raw ← (f.caseData.filing g.id p.demand (some (.atMoment h.start))).mapError (fun e => Issue.caseData (.source e))
  let current ← (f.caseData.filing g.id p.demand (some (.atMoment asOf))).mapError (fun e => Issue.caseData (.source e))
  if current.main.sent != raw.main.sent then return none
  if raw.main.toParty != g.guarantor then throw .wrongCase
  match ← (raw.requestArrival (.atMoment h.start)).mapError Issue.delivery with
  | .waiting => throw .beforeReceipt
  | .unknown => throw (.delivery .delivery)
  | .atTime _ => pure ()
  let checks ← h.grounds.mapM (plausible f g raw h.start)
  let why := if checks.contains .justified then .justified else
    if checks.contains .undetermined then .undetermined else .unjustified
  let clock ← (Examination.schedule f p.demand h.start).mapError Issue.review
  let within := match clock with
    | .running _ period => decide (h.start.day ≤ period.last)
    | _ => false
  let planned := h.duration.endAt h.start
  if planned.before h.start then throw .chronology
  let mut stop := planned
  if let some lift := h.lifted.filter (fun t => byTime t asOf) then
    if lift.before h.start then throw .chronology
    if lift.before planned then stop := lift
  return some ⟨h,why,within,planned,stop⟩

inductive Route (Key Party : Type) where
  | ordinary (result : Examination.Payment Party Key)
  | refuse (reasons : List (RefusalReason Key))
  | suspended (right : Obligation Party (Transfer Key)) (resumesNoLaterThan : Moment)
  | unresolvedHold (right : Obligation Party (Transfer Key))
  | paymentTimeUncertain (right : Obligation Party (Transfer Key))
  | payAfterHold (right : Obligation Party (Transfer Key))

/-- Приоритет у установленных препятствий по условиям гарантии. Если
остаток погашен, окончание приостановления не порождает нового долга. -/
def disposition (r : Examination.Report Key Party) (suspension : Option (Suspension Key)) : Route Key Party := Id.run do
  if !r.refusalReasons.isEmpty then return .refuse r.refusalReasons
  let some debt := r.outstanding | return .ordinary .noBalance
  let some s := suspension | return .ordinary r.payment
  if r.asOf.before s.act.start then return .ordinary r.payment
  if s.inForce r.asOf && r.asOf.before s.act.cap then
    match s.authority r.asOf with
    | .justified => return .suspended debt (if s.actualEnd.before s.act.cap then s.actualEnd else s.act.cap)
    | .undetermined => return .unresolvedHold debt
    | .unjustified => return .ordinary r.payment
  -- По п. 5 ст. 376 окончание осуществлённой приостановки не открывает
  -- новый срок рассмотрения. При необоснованной задержке остаётся и
  -- ответственность за ранее допущенное нарушение.
  if s.act.start.before s.actualEnd then
    match s.authority s.act.start with
    | .justified => return .payAfterHold debt
    | .undetermined =>
      if r.asOf.day ≤ r.period.last && r.decisions.recognizedAt.isNone then return .paymentTimeUncertain debt
    | .unjustified => pure ()
  return .ordinary r.payment

theorem payWhenProperHoldEnds (r : Examination.Report Key Party) (s : Suspension Key)
    (claim : Obligation Party (Transfer Key)) (valid : r.refusalReasons = [])
    (unpaid : r.outstanding = some claim) (started : r.asOf.before s.act.start = false)
    (ended : r.asOf.before s.actualEnd = false) (positive : s.act.start.before s.actualEnd = true)
    (lawful : s.authority s.act.start = .justified) :
    disposition r (some s) = .payAfterHold claim := by
  simp [disposition,valid,unpaid,started,Suspension.inForce,ended,positive,lawful]
  rfl

structure Report (Key Party : Type) where
  review : Examination.Report Key Party
  suspension : Option (Suspension Key)
  action : Route Key Party

def handle [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (asOf : Moment) : Except Issue (Option (Report Key Party)) := do
  let g ← original f p
  let acts ← decisions p g.guarantor asOf
  let some r ← (Examination.examine f p.demand acts asOf).mapError Issue.review | return none
  let s ← suspensionAt f p asOf
  return some ⟨r,s,disposition r s⟩

inductive Recipient where | beneficiary | principal deriving DecidableEq
inductive Information (Key : Type) where
  | refusalReasons (demand : Key)
  | holdReasonsAndTerm (demand : Key)
  deriving DecidableEq

structure Service (Key Party : Type) where
  duty : Obligation Party (Information Key)
  triggered : Moment
  firstDelivery : Option Moment
  completeAt : Option Moment
  /-- Отказ сообщается в пределах рассмотрения. Для приостановления
  действует «незамедлительно», без фиксированного количества часов. -/
  reviewDeadline : Option Nat

def Service.timeliness (s : Service Key Party) (asOf : Moment) (latestImmediate : Option Moment := none) :
    Examination.Promptness :=
  match s.reviewDeadline with
  | none => Examination.promptnessFrom s.triggered s.completeAt asOf latestImmediate
  | some last =>
    if asOf.before s.triggered then .notYetDue else
    match s.completeAt.filter (fun t => byTime t asOf) with
    | some t => if t.day ≤ last then .timely else .late
    | none => if last < asOf.day then .late else .open

private def earlier (a b : Moment) := if a.before b then a else b
private def firstDelivery (xs : List (Message Key Party)) : Option Moment :=
  xs.foldl (fun best m => some (best.elim m.delivered (earlier m.delivered))) none

private def beneficiaryAt (state : State Key Party) (t : Moment) : Except Issue Party := do
  if state.holders.any (fun h => h.1 = t) then throw .addresseeUncertain
  return state.holderAt t

private def service [DecidableEq Key] [DecidableEq Party] (state : State Key Party) (id : Key)
    (msgs : List (Message Key Party)) (atTime asOf : Moment) (who : Recipient)
    (hold : Option (Hold Key)) (last : Option Nat) : Except Issue (Service Key Party) := do
  let recipient := fun t => if who = .principal then pure state.initial.principal else beneficiaryAt state t
  let mut relevant := []
  for m in msgs do
    if m.decisionAt != atTime then continue
    if m.delivered.before atTime then throw .chronology
    if m.recipient != (← recipient m.delivered) then continue
    match hold,m.contents with
    | some _,.suspension .. | none,.refusal .. => relevant := m :: relevant
    | _,_ => pure ()
  let mut complete : Option (Moment × Party) := none
  for m in relevant do
    -- Оба элемента сообщения должны дойти до одного управомоченного лица.
    let seen := relevant.filter (fun x => x.recipient = m.recipient && byTime x.delivered m.delivered)
    let enough := match hold with
      | none => seen.any (fun x => match x.contents with | .refusal reasons => !reasons.isEmpty | _ => false)
      | some h =>
        let reasons := h.grounds.map Evidence.reason
        let hasTerm := seen.any (fun x => match x.contents with
          | .suspension _ (some d) => d.endAt atTime = h.duration.endAt atTime | _ => false)
        hasTerm && !reasons.isEmpty && reasons.all (fun reason => seen.any (fun x => match x.contents with
          | .suspension cited _ => cited.contains reason | _ => false))
    if enough && complete.all (fun prior => m.delivered.before prior.1) then complete := some (m.delivered,m.recipient)
  let creditor ← match complete with | some (_,person) => pure person | none => recipient asOf
  let action := if hold.isSome then Information.holdReasonsAndTerm id else .refusalReasons id
  return ⟨⟨state.initial.guarantor,creditor,.perform action⟩,atTime,firstDelivery relevant,complete.map Prod.fst,last⟩

/-- Уведомления о фактической приостановке проверяются даже тогда, когда
для разрешения спора о платеже пока недостаточно доказательств. -/
def holdNotices [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (asOf : Moment) : Except Issue (List (Service Key Party)) := do
  let g ← original f p
  let state ← (f.stateAt asOf).mapError Issue.caseData
  let msgs := observed p g.guarantor asOf
  let mut tasks := []
  if let some h := p.hold.filter (fun x => byTime x.start asOf) then
    let raw ← (f.caseData.filing g.id p.demand (some (.atMoment h.start))).mapError (fun e => Issue.caseData (.source e))
    if raw.main.toParty != g.guarantor then throw .wrongCase
    if h.start.before raw.main.sent then throw .beforeReceipt
    for who in [Recipient.beneficiary,.principal] do
      tasks := tasks ++ [← service state p.demand msgs h.start asOf who (some h) none]
  return tasks

def notices [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (asOf : Moment) : Except Issue (List (Service Key Party)) := do
  let mut tasks ← holdNotices f p asOf
  let state ← (f.stateAt asOf).mapError Issue.caseData
  let msgs := observed p state.initial.guarantor asOf
  let allActs ← decisions p state.initial.guarantor asOf
  let history ← (f.caseData.correction p.guarantee p.demand).mapError (fun e => Issue.caseData (.source e))
  let raw ← (f.caseData.filing p.guarantee p.demand (some (.atMoment asOf))).mapError (fun e => Issue.caseData (.source e))
  let edition := history.any (fun h => h.earlier.any (fun r => r.version.main.sent.before raw.main.sent))
  let acts := if edition then allActs.filter (fun e => !e.atTime.before raw.main.sent) else allActs
  let refusals := ((acts.filter (·.decision == .declined)).map Examination.Entry.atTime).eraseDups
  if !refusals.isEmpty then
    let clock ← (Examination.schedule f p.demand asOf).mapError Issue.review
    let .running received period := clock | throw .beforeReceipt
    for atTime in refusals do
      if atTime.before received then throw .beforeReceipt
      tasks := tasks ++ [← service state p.demand msgs atTime asOf .beneficiary none (some period.last)]
  else
    if let some r ← (Examination.examine f p.demand acts asOf).mapError Issue.review then
      if !r.refusalReasons.isEmpty then
        tasks := tasks ++ [← service state p.demand [] r.received asOf .beneficiary none (some r.period.last)]
  return tasks

/-- Причина была сообщена и причина даёт основание для отказа — отдельные
вопросы. Проверка может подтвердить один из нескольких указанных доводов. -/
inductive ExplanationCheck where | confirmed | unsupported | needsInspection deriving DecidableEq

def checkExplanation [DecidableEq Key] (r : Examination.Report Key Party)
    (why : List (Explanation Key)) : ExplanationCheck :=
  if why.any (fun e => match e with | .statutory ground => r.refusalReasons.contains ground | _ => false)
    then .confirmed
  else if r.outstanding.isSome || !why.any (fun e => match e with | .statutory _ => true | _ => false)
    then .unsupported
  else .needsInspection

structure Loss (Party : Type) where
  claimant : Party
  /-- Момент удержания, причинившего потерю. Сам расход может возникнуть позднее. -/
  withheldAt : Moment
  incurred : Moment
  causal : Option Bool
  amount : Option Nat
  deriving DecidableEq

structure Credit (Key Party : Type) where
  loss : Key
  recipient : Party
  atTime : Moment
  amount : Nat
  deriving DecidableEq

structure LossBook (Key Party : Type) where
  guarantee : Key
  demand : Key
  losses : List (Key × Loss Party) := []
  /-- Полученные суммы в счёт того же убытка, в том числе по другому основанию. -/
  receipts : List (Key × Credit Key Party) := []

private def unique [DecidableEq Key] [DecidableEq V] (rows : List (Key × V)) : Except Issue (List (Key × V)) := do
  let mut book : List (Key × V) := []
  for (id,row) in rows do
    if let some old := book.lookup id then
      if old != row then throw .inconsistentLoss
    else book := (id,row) :: book
  return book.reverse

/-- Остатки только по п. 4 ст. 376. Общая ответственность за просрочку,
а также самостоятельные последствия дефекта уведомления оцениваются отдельно. -/
def damages [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (book : LossBook Key Party) (asOf : Moment) : Except Issue (List (Obligation Party (Transfer Key))) := do
  let g ← original f p
  if book.guarantee != p.guarantee || book.demand != p.demand then throw .wrongCase
  let .money _ := g.subject | throw .wrongCase
  let losses ← unique (book.losses.filter fun x => byTime x.2.incurred asOf)
  let credits ← unique (book.receipts.filter fun x => byTime x.2.atTime asOf && x.2.amount > 0)
  for (_,c) in credits do
    let some l := losses.lookup c.loss | throw .inconsistentLoss
    if c.recipient != l.claimant || c.atTime.before l.incurred then throw .inconsistentLoss
  let state ← (f.stateAt asOf).mapError Issue.caseData
  let mut balances : List (Party × Nat) := []
  for (id,l) in losses do
    if l.incurred.before l.withheldAt then throw .chronology
    let mut due := 0
    if let some s ← suspensionAt f p l.withheldAt then
      if s.inForce l.withheldAt && l.causal != some false && l.amount != some 0 then
        if l.claimant = g.principal || l.claimant = (← beneficiaryAt state l.withheldAt) then
          match s.authority l.withheldAt with
          | .justified => pure ()
          | .undetermined => throw .holdUnresolved
          | .unjustified =>
            if l.causal.isNone then throw .causalLink
            let some n := l.amount | throw .lossUnproved
            due := n
    let paid := credits.foldl (fun n c => if c.2.loss = id then n + c.2.amount else n) 0
    if paid > due then throw .inconsistentLoss
    if due > paid && l.claimant != g.principal then
      -- Свой отказ бенефициар может распространить на собственный убыток.
      -- Право принципала перед банком принадлежит другому лицу.
      let own := {state.releases with ends := state.releases.ends.filter (fun e => state.holderAt e.atTime = l.claimant)}
      if !(← (own.keepsAccrued l.incurred asOf).mapError (fun why => Issue.caseData (.release why))) then continue
    balances := (l.claimant,due-paid) :: balances
  let persons := (balances.map Prod.fst).eraseDups
  return persons.filterMap fun who =>
    let n := balances.foldl (fun total x => if x.1 = who then total + x.2 else total) 0
    Money.paymentDuty g.guarantor who (Transfer.mk g.subject) n

end Obligations.IndependentGuarantee.GuaranteeResponse
