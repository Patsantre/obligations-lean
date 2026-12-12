import Obligations.GuaranteeVariation

/-! Сарбаш, гл. 3, § 19, с. 184–187. Уведомление принципала, срок
рассмотрения и документарная проверка по обычной денежной гарантии. -/
namespace Obligations.IndependentGuarantee.Examination
open Presentation Variation PerformanceTerm

variable {Key Party : Type}

inductive Issue where
  | caseData (why : Variation.Error)
  | packet (why : Presentation.Issue)
  | enclosuresUnproved | reviewClause (days : Nat) | decisionBeforeReceipt | conflictingDecisions
  deriving DecidableEq

private def readFiling [DecidableEq Key] (f : Variation.File Key Party) (id : Key) (asOf : Moment) :=
  (f.caseData.filing f.original.id id (some (.atMoment asOf))).mapError (fun e => Issue.caseData (.source e))

/-- Для обычного срока используется календарь из той же истории исполнения.
Условие за пределами моделируемого диапазона требует квалификации. -/
def reviewWindow (days : Option Nat) (cal : Calendar) (arrival : Moment) : Except Issue Window := do
  let n := days.getD 5
  if h : 0 < n ∧ n ≤ 30 then
    return (Allowance.calendarDays n h.1).window cal arrival.day
  throw (.reviewClause n)

theorem statutoryFirstDay (cal : Calendar) (m : Moment) :
    (reviewWindow none cal m).map Window.first = .ok (m.day + 1) := rfl

theorem validReviewDays (n : Nat) (valid : 0 < n ∧ n ≤ 30) (cal : Calendar) (m : Moment) :
    (reviewWindow (some n) cal m).map (fun w => (w.first,w.last)) =
      .ok (m.day + 1,cal.lastDay (m.day + n)) := by
  simp [reviewWindow,valid,Allowance.window,Window.extendEnd]
  rfl

/-- Номер конверта и позиция приложения в его установленной описи.
Даже две копии документов одного вида различимы. -/
inductive Task where
  | notify | copyRequest | copyAnnex (packet position : Nat)
  deriving DecidableEq

structure Notice (Key Party : Type) where
  guarantee : Key
  demand : Key
  guarantor : Party
  principal : Party
  /-- Юридически состоявшееся уведомление или передача указанных копий. -/
  atTime : Moment
  actions : List Task

structure NoticeDuty where
  action : Task
  received : Moment
  doneAt : Option Moment
  deriving DecidableEq

inductive Promptness where | notYetDue | open | timely | late | needsFacts deriving DecidableEq

/-- Последний допустимый момент устанавливается из обстоятельств для данного
действия. Выдуманного числа дней для слов «без промедления» нет. -/
def promptnessFrom (trigger : Moment) (doneAt : Option Moment) (asOf : Moment) (latest : Option Moment) : Promptness :=
  if asOf.before trigger then .notYetDue else match doneAt.filter (fun t => byTime t asOf),latest with
  | some t,_ => if t = trigger then .timely else
      match latest with
      | some last => if t.before trigger || last.before t then .late else .timely
      | none => .needsFacts
  | none,some last => if last.before asOf then .late else .open
  | none,none => .needsFacts

def NoticeDuty.promptness (d : NoticeDuty) (asOf : Moment) (latest : Option Moment) : Promptness :=
  promptnessFrom d.received d.doneAt asOf latest

structure Forward (Key : Type) where
  guarantee : Key
  demand : Key
  action : Task
  deriving DecidableEq

structure NoticeReport (Key Party : Type) where
  guarantee : Key
  demand : Key
  guarantor : Party
  principal : Party
  request : Arrival
  duties : List NoticeDuty := []
  /-- Опись или доставка части относящихся к требованию материалов спорна. -/
  inventoryOpen : Bool := false
  deriving DecidableEq

def NoticeReport.outstanding (r : NoticeReport Key Party) : List (Obligation Party (Forward Key)) :=
  (r.duties.filter fun d => d.doneAt.isNone).map fun d =>
    ⟨r.guarantor,r.principal,.perform ⟨r.guarantee,r.demand,d.action⟩⟩

private def earlier (one two : Moment) := if one.before two then one else two

private def noticeDuty (actions : List (Notice Key Party)) (action : Task) (received : Moment) : NoticeDuty :=
  let doneAt := actions.foldl (fun best e =>
    if byTime received e.atTime && e.actions.contains action then
      some (best.elim e.atTime (earlier e.atTime)) else best) (none : Option Moment)
  ⟨action,received,doneAt⟩

/-- Проверка уведомления доступна и для неполного или просроченного требования.
Передаче подлежат копии всех относящихся документов, включая необязательные. -/
def noticeToPrincipal [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party)
    (id : Key) (history : List (Notice Key Party)) (asOf : Moment) : Except Issue (NoticeReport Key Party) := do
  let raw ← readFiling f id asOf
  let g ← f.originalTerms.mapError Issue.caseData
  let report : NoticeReport Key Party := ⟨g.id,id,g.guarantor,g.principal,.waiting,[],false⟩
  if raw.main.toParty != g.guarantor then return report
  let arrival ← (raw.requestArrival (.atMoment asOf)).mapError Issue.packet
  let .atTime received := arrival | return {report with request := arrival,inventoryOpen := arrival == .unknown}
  let actions := history.filter fun e => e.guarantee = g.id && e.demand = id &&
    e.guarantor = g.guarantor && e.principal = g.principal && byTime e.atTime asOf
  let mut duties := [noticeDuty actions .notify received, noticeDuty actions .copyRequest received]
  let mut unknown := false
  let mut index := 0
  for packet in raw.main :: raw.additions do
    if raw.related packet then
      match ← (packet.arrival (.atMoment asOf)).mapError Issue.packet with
      | .atTime t =>
        let available := if t.before received then received else t
        for pos in List.range packet.annexes.length do
          duties := duties ++ [noticeDuty actions (.copyAnnex index pos) available]
        if !packet.inventoryKnown then unknown := true
      | .unknown => unknown := true
      | .waiting => pure ()
    index := index + 1
  return {report with request := arrival,duties := duties,inventoryOpen := unknown}

private def bothArrived (a b : Arrival) : Arrival :=
  match a,b with
  | .waiting,_ | _,.waiting => .waiting
  | .atTime x,.atTime y => .atTime (if x.before y then y else x)
  | _,_ => .unknown

private structure Bundle (Key Party : Type) where
  arrival : Arrival
  possibleArrival : Arrival
  uncertainContents : Bool
  filing : Filing Key Party

private def bundleAt [DecidableEq Key] [DecidableEq Party] (raw : Filing Key Party)
    (asOf : Moment) : Except Issue (Bundle Key Party) := do
  let mut arrived ← (raw.requestArrival (.atMoment asOf)).mapError Issue.packet
  let mut possible := arrived
  let mut uncertain := false
  let mut extra := []
  for packet in raw.additions.filter raw.related do
    if !byTime packet.sent asOf || packet.accompaniesRequest == some false ||
        (packet.inventoryKnown && packet.annexes.isEmpty) then continue
    let delivery ← (packet.arrival (.atMoment asOf)).mapError Issue.packet
    if packet.accompaniesRequest == some true then extra := extra ++ [packet]
    if packet.accompaniesRequest == some true && !packet.annexes.isEmpty then
      arrived := bothArrived arrived delivery
    else
      possible := bothArrived possible delivery
      uncertain := true
  return ⟨arrived,bothArrived arrived possible,uncertain,{raw with additions := extra}⟩

inductive Schedule where
  | otherAddressee | awaiting | receiptUnproved | running (received : Moment) (period : Window)
  deriving DecidableEq

/-- Срок считается по фактически предъявленному комплекту. Отсутствие
обязательного по гарантии приложения может повлечь отказ, но само по себе
не оставляет полученное письмо без срока для ответа. -/
def schedule [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party)
    (id : Key) (asOf : Moment) : Except Issue Schedule := do
  let raw ← readFiling f id asOf
  let g ← f.originalTerms.mapError Issue.caseData
  if raw.main.toParty != g.guarantor then return .otherAddressee
  match ← (raw.requestArrival (.atMoment asOf)).mapError Issue.packet with
  | .waiting => return .awaiting
  | .unknown => return .receiptUnproved
  | .atTime _ => pure ()
  let bundle ← bundleAt raw asOf
  if bundle.possibleArrival != bundle.arrival then throw .enclosuresUnproved
  match bundle.arrival with
  | .waiting => return .awaiting
  | .unknown => return .receiptUnproved
  | .atTime t => return .running t (← reviewWindow g.reviewDays f.caseData.calendar t)

/-- Полученное требование без отдельных относящихся к нему конвертов:
период начинается от получения основного пакета, независимо от того,
устранены ли все недостатки содержания. -/
theorem schedule_received_packet [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party)
    (id : Key) (asOf received : Moment) (raw : Filing Key Party) (g : Terms Key Party)
    (selected : f.caseData.filing f.original.id id (some (.atMoment asOf)) = .ok raw)
    (terms : f.originalTerms = .ok g) (address : raw.main.toParty = g.guarantor)
    (arrived : raw.requestArrival (.atMoment asOf) = .ok (.atTime received))
    (alone : raw.additions.filter raw.related = []) :
    schedule f id asOf = (reviewWindow g.reviewDays f.caseData.calendar received).map (Schedule.running received) := by
  have self : received.before received = false := by simp [Surety.Moment.before]
  cases w : reviewWindow g.reviewDays f.caseData.calendar received <;>
    simp [schedule,readFiling,bundleAt,selected,terms,address,arrived,alone,bothArrived,self,
      bind,Except.bind,pure,Except.pure,Except.mapError,Except.map,w]

inductive Decision where | recognized | declined deriving DecidableEq
structure Entry (Key Party : Type) where
  guarantee : Key
  demand : Key
  guarantor : Party
  atTime : Moment
  decision : Decision
  deriving DecidableEq

structure Decisions where
  first : Option (Moment × Decision) := none
  latest : Option (Moment × Decision) := none
  recognizedAt : Option Moment := none
  deriving DecidableEq

private def decisionsAt [DecidableEq Key] [DecidableEq Party] (g : Terms Key Party) (id : Key)
    (entries : List (Entry Key Party)) (received asOf : Moment) : Except Issue Decisions := do
  let relevant := entries.filter fun e => e.guarantee = g.id && e.demand = id &&
    e.guarantor = g.guarantor && byTime e.atTime asOf
  let mut result : Decisions := {}
  for e in relevant do
    if e.atTime.before received then throw .decisionBeforeReceipt
    if relevant.any (fun o => o.atTime = e.atTime && o.decision != e.decision) then throw .conflictingDecisions
    let record := some (e.atTime,e.decision)
    if result.first.all (fun x => e.atTime.before x.1) then result := {result with first := record}
    if result.latest.all (fun x => x.1.before e.atTime) then result := {result with latest := record}
    if e.decision = .recognized && result.recognizedAt.all (fun t => e.atTime.before t) then
      result := {result with recognizedAt := some e.atTime}
  return result

inductive Timeliness where | withinPeriod | noDecisionAfterPeriod | decidedInTime | decidedLate
  deriving DecidableEq

def Decisions.timeliness (d : Decisions) (w : Window) (asOf : Moment) : Timeliness :=
  match d.first with
  | some (t,_) => if t.day ≤ w.last then .decidedInTime else .decidedLate
  | none => if asOf.day ≤ w.last then .withinPeriod else .noDecisionAfterPeriod

structure Report (Key Party : Type) where
  asOf : Moment
  received : Moment
  period : Window
  documentary : Assessment Key
  decisions : Decisions
  reviewTiming : Timeliness
  /-- Остаток по надлежащему требованию с учётом платежей и уступок. -/
  outstanding : Option (Obligation Party (Transfer Key))
  refusalReasons : List (RefusalReason Key) := []

inductive Payment (Party Key : Type) where
  | noBalance | underReview (claim : Obligation Party (Transfer Key))
  | payOnRecognition (claim : Obligation Party (Transfer Key))
  | outstandingAfterDeadline (claim : Obligation Party (Transfer Key))

/-- Для обычного порядка без отдельного срока платежа. На последнем дне
банк ещё может своевременно закончить рассмотрение и исполнить требование. -/
def Report.payment (r : Report Key Party) : Payment Party Key :=
  match r.outstanding with
  | none => .noBalance
  | some claim => if r.period.last < r.asOf.day then .outstandingAfterDeadline claim
    else if r.decisions.recognizedAt.isSome then .payOnRecognition claim else .underReview claim

theorem silenceDoesNotRemoveBalance (r : Report Key Party) (claim : Obligation Party (Transfer Key))
    (unpaid : r.outstanding = some claim) (expired : r.period.last < r.asOf.day) :
    r.payment = .outstandingAfterDeadline claim := by simp [Report.payment,unpaid,expired]

/-- Обычное рассмотрение, без установленного приостановления платежа.
Решение банка фиксируется независимо от объективной проверки. Отказ
или молчание сами по себе не устраняют надлежащее требование. -/
def examine [DecidableEq Key] [DecidableEq Party] (f : Variation.File Key Party) (id : Key)
    (entries : List (Entry Key Party)) (asOf : Moment) : Except Issue (Option (Report Key Party)) := do
  let clock ← schedule f id asOf
  if clock = .receiptUnproved then throw (.packet .delivery)
  let .running received period := clock | return none
  let g ← f.originalTerms.mapError Issue.caseData
  let raw ← readFiling f id asOf
  let bundle ← bundleAt raw asOf
  if bundle.uncertainContents then
    let mainOnly := {raw with additions := []}
    let .assembled _ ← (mainOnly.inspect g.presentation (.atMoment asOf)).mapError Issue.packet
      | throw .enclosuresUnproved
  let examined := bundle.filing
  let replace := fun (r : Filing Key Party) =>
    if r.main.guarantee = g.id && r.main.demand = id && r.main.sent = raw.main.sent then examined else r
  let histories := f.caseData.corrections.map fun h =>
    let rounds := h.earlier.map fun round => {round with version := replace round.version}
    {h with earlier := rounds}
  let presented := {f with caseData := {f.caseData with
    filings := f.caseData.filings.map (fun (records : List (Filing Key Party)) => records.map replace),corrections := histories}}
  let formal ← (presented.filingStatus id asOf).mapError Issue.caseData
  let history ← (f.caseData.correction g.id id).mapError (fun e => Issue.caseData (.source e))
  let edition := history.any (fun h => h.earlier.any (fun r => r.version.main.sent.before raw.main.sent))
  let current := if edition then entries.filter (fun e => !e.atTime.before raw.main.sent) else entries
  let decisions ← decisionsAt g id current received asOf
  let balance ← (presented.claimFiling id asOf).mapError Issue.caseData
  let reasons ← (presented.refusalReasons examined formal asOf).mapError Issue.caseData
  return some ⟨asOf,received,period,formal,decisions,decisions.timeliness period asOf,balance,reasons⟩

end Obligations.IndependentGuarantee.Examination
