import Obligations.GuaranteeResponse
import Obligations.InterestForUse
import Obligations.PenaltyJudgment

/-! Сарбаш, гл. 3, § 22, с. 192–193. Исполнение по гарантии и собственная
ответственность гаранта. Денежные величины дела выражены в одной единице. -/
namespace Obligations.IndependentGuarantee.GuarantorLiability
open Variation GuaranteeResponse CurrencyClause
variable {Key Party : Type}

inductive Issue where
  | response (why : GuaranteeResponse.Issue) | file (why : Variation.Error)
  | currency | caseMismatch | paymentTime | reasonForDelay | rate | rounding
  | factsOfLoss | title | duplicate | limit | otherClaims | penaltyTerms
  deriving DecidableEq

/-- Основания для применения заранее оговорённого ограничения.
Последний вариант означает, что оценка доказательств ещё не закончена. -/
inductive Conduct where
  | absenceOfIntentProved | intentional | absenceNotProvedInCourt | unresolved
  deriving DecidableEq

/-- Судебно или договорно установленный день начала просрочки, когда
дата зависит от особого условия выплаты либо от окончания приостановления. -/
structure Timing where
  special : Bool := false
  firstLate : Option Nat := none
  /-- Влияние спорной приостановки или её внутридневной границы
  на начисление именно за данный календарный день. -/
  disputedDay : Nat → Option Bool := fun _ => none
  /-- Установленная база процентов за день внутридневного освобождения:
  например, часть исполнена платёжным поручением, а остаток прощён. -/
  extinctionDayBase : Nat → Option Nat := fun _ => none

structure Interest where
  calendar : Nat → InterestForUse.Day
  responsibility : Nat → Penalty.Liability := fun _ => .liable
  /-- Установленный последний день для начисления при прямо сокращённом периоде. -/
  lastDay : Option Nat := none
  /-- Если неустойка исключает ст. 395, размер присуждённой неустойки
  и порядок её соотношения с убытками требуют отдельного расчёта. -/
  displacedByPenalty : Bool := false
  rounding : Rounding := .exact

inductive Origin where
  | sameDelay | otherBankBreach | principalBreach
  deriving DecidableEq

structure Loss (Party : Type) where
  origin : Origin
  /-- Нарушение, вызвавшее потерю, и день, когда потеря понесена. -/
  breach : Moment
  incurred : Moment
  injured : Party
  /-- Доказаны собственное нарушение банка и причинная связь. -/
  attributable : Option Bool
  amount : Option Nat
  deriving DecidableEq

abbrev ReceiptOfRedress := Cover.Receipt

/-- Уже установленная неустойка за тот же эпизод, с результатом
проверки по ст. 333 и правилом о зачёте убытков из § 5 главы 3. -/
structure PenaltyAward (Key Party : Type) where
  guarantee : Key
  demand : Key
  cash : Key
  debtor : Party
  creditor : Party
  assessedAt : Moment
  throughDay : Nat
  decision : Penalty.Decision
  damagesRule : Penalty.DamagesRule

structure Evidence (Key Party : Type) where
  guarantee : Key
  demand : Key
  cash : Key
  timing : Timing := {}
  /-- Общий для включённых нарушений вывод о поведении банка. Если оценки
  различаются и доли не установлены, оставляем вопрос открытым. -/
  conduct : Conduct := .unresolved
  losses : List (Key × Loss Party) := []
  penalty : Option (PenaltyAward Key Party) := none
  redress : List (Key × ReceiptOfRedress Key Party) := []
  /-- Кому принадлежит уже возникшее требование об убытках после смены
  бенефициара, если это влияет на расчёт для нынешнего правообладателя. -/
  lossOwner : Key → Option Party := fun _ => none
  /-- Установленная часть общего лимита, отведённая другим непогашенным
  требованиям при конкуренции; сюда не входят уже учтённые выплаты. -/
  reservedForOthers : Option Nat := none

/-- Общая выписка для внешней ответственности и её внутреннего покрытия.
Платёж третьего лица может погасить требование фонда. Кто понёс расход,
проверяется в отношениях банка с принципалом. -/
def Evidence.withCoverPayments (e : Evidence Key Party) (a : Cover.Account Key Party) : Evidence Key Party :=
  {e with redress := e.redress ++ a.settlements.map fun (id,row) => (id,row.receipt)}

structure Award (Key Party : Type) where
  performance : Option (Obligation Party (Transfer Key))
  interest : Nat
  penalty : Nat
  sameDelayLoss : Nat
  otherLoss : Nat
  /-- Весь размер ответственности по оценённому требованию до вычета полученного. -/
  grossLiability : Nat
  satisfied : Nat
  additional : Option (Obligation Party (Transfer Key))

def excessLoss (interest loss : Nat) := loss - interest

theorem noDoubleRecovery (interest loss : Nat) :
    interest + excessLoss interest loss = max interest loss := by unfold excessLoss; omega

private def quantity (d : Option (Obligation Party (Transfer Key))) : Nat :=
  match d with | some ⟨_,_,.perform a⟩ => a.quantity | _ => 0

private def firstLate (t : Timing) (day : Nat) : Except Issue Bool :=
  match t.firstLate with | some first => .ok (decide (first ≤ day)) | none => .error .paymentTime

private def disputed (t : Timing) (day : Nat) : Except Issue Bool :=
  (t.disputedDay day).elim (.error .paymentTime) Except.ok

/-- Срез для дневного начисления с учётом уже установленных погашений. -/
def openingFileForDay (f : File Key Party) (day : Nat) (asOf : Moment) : File Key Party :=
  let c := f.caseData
  let prior := (c.receivedAt asOf.day).filter (fun r => r.day < day)
  {f with caseData := {c with receipts := prior, offsets := []}}

/-- База на начало календарного дня. Дневная выплата основного долга
уменьшает базу следующего дня. Установленный позже зачёт учитывается
с даты его погашающего эффекта в пределах принятых доказательств. -/
def lateBase [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (timing : Timing) (day : Nat) (asOf : Moment) : Except Issue Nat := do
  if asOf.day < day then return 0
  let morning := openingFileForDay f day asOf
  let some r ← (handle morning p ⟨day,0⟩).mapError Issue.response | return 0
  let amount := quantity r.review.outstanding
  if amount = 0 || !r.review.refusalReasons.isEmpty then return 0
  let late ← match r.action with
    | .suspended .. => pure false
    | .unresolvedHold .. | .paymentTimeUncertain .. => disputed timing day
    | .payAfterHold .. =>
      if timing.special || timing.firstLate.isSome then firstLate timing day else
        match r.suspension with
        | some s => if min s.actualEnd.day s.act.cap.day < day then pure true else disputed timing day
        | none => throw .paymentTime
    | .ordinary _ =>
      if timing.special then firstLate timing day else
        pure (decide (r.review.period.last < day) || r.review.decisions.recognizedAt.any (·.day < day))
    | .refuse _ => pure false
  -- Если значимая приостановка началась/окончилась внутри оцениваемого
  -- дня, режим в полночь сам по себе не определяет судьбу целого дня.
  if let some h := p.hold then
    let stop := (h.lifted.filter (fun atTime => byTime atTime asOf && atTime.before (h.duration.endAt h.start))).getD
      (h.duration.endAt h.start)
    let startsToday := h.start.day = day && h.start.withinDay > 0 && byTime h.start asOf
    let endsToday := stop.day = day && stop.withinDay > 0 && byTime stop asOf
    if (startsToday && late) || endsToday then
      let some s ← (suspensionAt morning p h.start).mapError Issue.response | return if late then amount else 0
      if s.authority h.start != .unjustified then
        return if ← disputed timing day then amount else 0
  if late && f.events.any (fun e => match e.event with
      | .ending _ => e.atTime.day = day && byTime e.atTime asOf | _ => false) then
    let s ← (f.stateAt asOf).mapError Issue.file
    if let .complete filed _ := r.review.documentary then
      let relevant := s.releases.ends.any fun e => e.atTime.day = day && e.atTime.withinDay > 0 &&
        (!e.scope.savedDemands.contains p.demand || !filed.before e.atTime || e.scope.priorLiability != .retained)
      if relevant then
        let some n := timing.extinctionDayBase day | throw .paymentTime
        if n > amount then throw .paymentTime
        return n
  return if late then amount else 0

/-- Когда приостановка действует на начало дня и не оканчивается внутри
него, положительный остаток требования не создаёт процентной базы за день. -/
theorem suspendedDayBase [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (p : Proceedings Key Party) (timing : Timing) (day : Nat) (asOf : Moment)
    (h : Hold Key) (r : GuaranteeResponse.Report Key Party)
    (debt : Obligation Party (Transfer Key)) (untilTime : Moment)
    (hold : p.hold = some h) (past : day ≤ asOf.day)
    (seen : handle (openingFileForDay f day asOf) p ⟨day,0⟩ = .ok (some r))
    (route : r.action = .suspended debt untilTime)
    (noEnd : ∀ t, t = h.duration.endAt h.start ∨ h.lifted = some t → t.day ≠ day ∨ t.withinDay = 0) :
    lateBase f p timing day asOf = .ok 0 := by
  let stop := (h.lifted.filter (fun t => byTime t asOf && t.before (h.duration.endAt h.start))).getD
    (h.duration.endAt h.start)
  have choice : stop = h.duration.endAt h.start ∨ h.lifted = some stop := by
    cases lifted : h.lifted with
    | none => simp [stop,lifted,Option.filter,Option.getD]
    | some t =>
      cases keep : byTime t asOf && t.before (h.duration.endAt h.start) <;>
        simp [stop,lifted,Option.filter,Option.getD,keep]
  have no := noEnd stop choice
  dsimp only [stop] at no
  unfold lateBase
  rcases no with boundary | boundary <;>
    simp [Nat.not_lt.mpr past,seen,route,hold,boundary,bind,Except.bind,pure,Except.pure,Except.mapError]


private def accrued [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (timing : Timing) (rates : Interest) (asOf : Moment) (ends : Release.Book Key Party) : Except Issue (Nat × Option Moment) := do
  let raw ← (f.caseData.filing p.guarantee p.demand (some (.atMoment asOf))).mapError (fun e => Issue.file (.source e))
  let hist ← (f.caseData.correction p.guarantee p.demand).mapError (fun e => Issue.file (.source e))
  let start := hist.bind (fun h => h.earlier.head?.map (fun r => r.version.main.sent.day)) |>.getD raw.main.sent.day
  let last := min asOf.day (rates.lastDay.getD asOf.day)
  let mut total := Nominal.whole 0
  let mut first := none
  for offset in List.range (last + 1 - start) do
    let day := start + offset
    if rates.responsibility day = .excused then continue
    -- Согласованное освобождение от прежних процентов не требует знать
    -- их ставку. Для пограничного дня проверяется отдельно оставшаяся база.
    let future := {ends with ends := ends.ends.filter (fun e => e.atTime.day > day)}
    let keep := future.keepsAccrued ⟨day,0⟩ asOf
    if let .ok false := keep then continue
    let sameDay := ends.ends.filter (fun e => e.atTime.day = day && e.scope.priorLiability = .released)
    if sameDay.any (fun e => !e.scope.savedDemands.contains p.demand) then continue
    let base ← lateBase f p timing day asOf
    if base > 0 then
      let _ ← keep.mapError (fun why => Issue.file (.release why))
    if base = 0 then continue
    if rates.responsibility day = .unknown then throw .reasonForDelay
    if rates.displacedByPenalty then throw .penaltyTerms
    if first.isNone then first := some (⟨day,0⟩ : Moment)
    let cal := rates.calendar day
    let some bps := cal.specificBps.orElse (fun _ => cal.keyBps) | throw .rate
    total := InterestForUse.add total (InterestForUse.dailyAmount base bps cal.year)
  let amount ← (total.quote .one rates.rounding).mapError (fun _ => Issue.rounding)
  return (amount,first)

private def unique [DecidableEq Key] [DecidableEq α] (xs : List (Key × α)) : Except Issue (List (Key × α)) := do
  let mut rows := []
  for (id,item) in xs do
    if let some existing := rows.lookup id then
      if existing != item then throw .duplicate
    else rows := (id,item) :: rows
  return rows

/-- Перенос одной установленной потери бенефициара из дела по п. 4 ст. 376.
Для зачёта процентов отдельно устанавливается, вызвана ли потеря той же
просрочкой. Компенсация переносится по факту получения с прежним номером. -/
def Evidence.withHoldLoss [DecidableEq Key] [DecidableEq Party] (e : Evidence Key Party)
    (f : File Key Party) (p : Proceedings Key Party) (book : LossBook Key Party)
    (id : Key) (sameDelay : Option Bool) (asOf : Moment) : Except Issue (Evidence Key Party) := do
  if e.guarantee != p.guarantee || e.demand != p.demand || book.guarantee != p.guarantee ||
      book.demand != p.demand then throw .caseMismatch
  let rows ← unique (book.losses.filter fun x => byTime x.2.incurred asOf && x.1 = id)
  let some loss := rows.lookup id | return e
  let s ← (f.stateAt asOf).mapError Issue.file
  if s.initial.subject != .money e.cash then throw .currency
  if s.holders.any (fun h => h.1 = loss.withheldAt) then throw .title
  if loss.claimant != s.holderAt loss.withheldAt then return e
  let slice := {book with losses := rows, receipts := book.receipts.filter (fun x => x.2.loss = id && byTime x.2.atTime asOf)}
  -- Полный и непогашенный размеры вычисляет та же проверка § 21.
  let gross ← (GuaranteeResponse.damages f p {slice with receipts := []} asOf).mapError Issue.response
  let _ ← (GuaranteeResponse.damages f p slice asOf).mapError Issue.response
  let value := quantity (gross.find? (fun d => d.creditor = loss.claimant))
  if value = 0 then return e
  let some overlaps := sameDelay | throw .factsOfLoss
  let cause := if overlaps then Origin.sameDelay else .otherBankBreach
  let item : Loss Party := ⟨cause,loss.withheldAt,loss.incurred,loss.claimant,some true,some value⟩
  let payments := slice.receipts.map fun (key,r) =>
    (key, (⟨book.guarantee,book.demand,r.recipient,e.cash,r.atTime,r.amount,some true⟩ : ReceiptOfRedress Key Party))
  return {e with losses := (id,item) :: e.losses, redress := payments ++ e.redress}

def applyLimit (amount : Nat) (available : Option Nat) (conduct : Conduct) : Except Issue Nat := do
  let some n := available | return amount
  if amount ≤ n then return amount
  match conduct with
  | .absenceOfIntentProved => return n
  | .intentional | .absenceNotProvedInCourt => return amount
  | .unresolved => throw .limit

theorem interestCanExceedGuarantee (face interest loss : Nat) (conduct : Conduct) (greater : face < interest) :
    ∃ due, applyLimit (interest + excessLoss interest loss) none conduct = .ok due ∧ face < due := by
  refine ⟨_,rfl,?_⟩
  omega

theorem intentionalBreachKeepsLiability (amount cap : Nat) :
    applyLimit amount (some cap) .intentional = .ok amount := by
  simp [applyLimit]; rfl

/-- Изменение оговорки до предъявления и оговорка только для будущих
требований имеют определённый эффект. Для изменения, распространённого
на предъявленное требование, нужна оценка его действия на уже возникшую
ответственность. Лимит по текущей редакции сам по себе её не прекращает. -/
private def limitFor [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (s : State Key Party)
    (p : Proceedings Key Party) (asOf : Moment) (firstBreach : Option Moment) : Except Issue LiabilityLimit := do
  let changes := s.revisions.filterMap fun r => match r.change with
    | .liabilityLimit clause => some (r.atTime,r.reach,clause)
    | _ => none
  if changes.isEmpty then return s.initial.liabilityLimit
  let raw ← (f.caseData.filing p.guarantee p.demand (some (.atMoment asOf))).mapError (fun e => Issue.file (.source e))
  let record ← (raw.inspect s.initial.presentation (.atMoment asOf)).mapError (fun e => Issue.file (.source (.presentation e)))
  let filed ← match record with
    | .assembled times => (f.caseData.filedAt raw s.initial.presentation times (.atMoment asOf)).mapError (fun e => Issue.file (.source e))
    | _ => raw.main.filingTime s.initial.presentation.deadline (.atMoment asOf) |>.mapError (fun e => Issue.file (.source (.presentation e)))
  let .atTime stamp := filed | return .interpretationRequired
  let mut result := s.initial.liabilityLimit
  for (time,reach,clause) in changes do
    if time.before stamp then result := clause else
      if time = stamp then throw (.file .collision)
      match reach with
      | .laterDemands => pure ()
      | .including ids =>
        if ids.contains p.demand && clause != result then
          result := if firstBreach.any time.before then clause else .interpretationRequired
      | .needsInterpretation => if clause != result then result := .interpretationRequired
  return result

/-- Выплаты по подходящей гарантии и валюте до даты расчёта включительно.
Повторы и противоречия сверяются по номеру проводки. -/
def Evidence.posted [DecidableEq Key] [DecidableEq Party] (e : Evidence Key Party)
    (g : Terms Key Party) (asOf : Moment) : Except Issue (List (Key × ReceiptOfRedress Key Party)) :=
  unique (e.redress.filter fun x => x.2.guarantee = g.id && x.2.cash = e.cash && byTime x.2.atTime asOf)

/-- Для конкуренции требований важна редакция на дату расчёта.
Позднейшее исправление не скрывает уже отправленную версию. Если журнал
повреждён, сохраняем проверку даты имеющегося пакета. Для подтверждения
полноты списка нужна отдельная проверка журнала. -/
def sentBy [DecidableEq Key] (c : Case Key Party) (asOf : Moment)
    (raw : Presentation.Filing Key Party) : Bool :=
  let version := c.filing raw.main.guarantee raw.main.demand (some (.atMoment asOf))
  byTime (version.toOption.getD raw).main.sent asOf

/-- Учёт исполненного и оставшегося лимита после оценки потерь и санкций. -/
def settle [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (e : Evidence Key Party) (asOf : Moment) (s : State Key Party)
    (performance : Option (Obligation Party (Transfer Key)))
    (interest sanction delayLoss damagesAbove otherLoss : Nat) (limit : LiabilityLimit) :
    Except Issue (Award Key Party) := do
  let g := s.initial
  let holder := s.holderAt asOf
  let monetary := match g.subject with | .money _ => true | _ => false
  let gross := interest + sanction + damagesAbove + otherLoss
  let mut received := 0
  let mut otherPaid := 0
  for (_,r) in ← e.posted g asOf do
    if r.amount = 0 || r.discharges = some false then continue
    if r.demand != p.demand && limit = .ordinary then continue
    if r.discharges.isNone then throw .title
    if r.demand = p.demand && (← (s.releases.keepsAccrued r.atTime asOf).mapError (fun why => Issue.file (.release why))) then
      received := received+r.amount
    else otherPaid := otherPaid+r.amount
  let mut available := none
  match limit with
  | .ordinary => pure ()
  | .interpretationRequired => throw .limit
  | .additional cap | .includingPrincipal cap =>
    let others := (f.caseData.filings.getD []).any (fun raw => raw.main.guarantee = g.id &&
      raw.main.demand != p.demand && sentBy f.caseData asOf raw)
    if others && e.reservedForOthers.isNone then throw .otherClaims
    let allocated := otherPaid + e.reservedForOthers.getD 0
    if limit = .includingPrincipal cap then
      if !monetary then throw .currency
      let paid ← (f.principalPaid asOf).mapError Issue.file
      available := some (cap - (paid + quantity performance + allocated))
    else available := some (cap - allocated)
  let liability ← applyLimit gross available e.conduct
  let additional := Money.paymentDuty g.guarantor holder (Transfer.mk (.money e.cash)) (liability - received)
  return ⟨performance,interest,sanction,delayLoss,otherLoss,liability,received,additional⟩

/-- Банковская гарантия и полная уступка с переходом сопутствующих
процентов. Самостоятельная позиция по убыткам требует принадлежности
права именно этому бенефициару. -/
def assess [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (p : Proceedings Key Party)
    (e : Evidence Key Party) (rates : Interest) (asOf : Moment) : Except Issue (Award Key Party) := do
  let s ← (f.stateAt asOf).mapError Issue.file
  let g := s.initial
  if e.guarantee != p.guarantee || e.demand != p.demand || g.id != e.guarantee then throw .caseMismatch
  let holder := s.holderAt asOf
  let someReport ← (handle f p asOf).mapError Issue.response
  let performance := someReport.bind (fun report => report.review.outstanding)
  let monetary := match g.subject with | .money _ => true | _ => false
  if let .money key := g.subject then if e.cash != key then throw .currency
  let (interest,started) ← if monetary && (!rates.displacedByPenalty || e.penalty.isNone) then
    accrued f p e.timing rates asOf s.releases else pure (0,none)
  let mut firstBreach := started
  let mut delayLoss := 0
  let mut otherLoss := 0
  for (id,loss) in ← unique (e.losses.filter fun x => byTime x.2.incurred asOf) do
    if loss.origin = .principalBreach || loss.attributable = some false || loss.amount = some 0 then continue
    if loss.incurred.before loss.breach then throw .factsOfLoss
    if (← (f.opening (.atMoment loss.breach)).mapError Issue.file).isNone then throw .factsOfLoss
    if s.holders.any (fun h => h.1 = loss.breach) then throw .title
    if loss.injured != s.holderAt loss.breach then continue
    if loss.injured != holder then
      let some owner := e.lossOwner id | throw .title
      if owner != holder then continue
    let survives := s.releases.keepsAccrued loss.incurred asOf
    if let .ok false := survives then continue
    if loss.origin = .sameDelay then
      if rates.responsibility loss.breach.day = .excused then continue
      if (← lateBase f p e.timing loss.breach.day asOf) = 0 then continue
      if rates.responsibility loss.breach.day = .unknown then throw .reasonForDelay
    let _ ← survives.mapError (fun why => Issue.file (.release why))
    if loss.attributable.isNone then throw .factsOfLoss
    let some n := loss.amount | throw .factsOfLoss
    if firstBreach.all loss.breach.before then firstBreach := some loss.breach
    if loss.origin = .sameDelay then delayLoss := delayLoss+n else otherLoss := otherLoss+n
  let mut sanction := 0
  let mut damagesAbove := excessLoss interest delayLoss
  if let some award := e.penalty then
    if !rates.displacedByPenalty then throw .penaltyTerms
    if award.guarantee != g.id || award.demand != p.demand || award.cash != e.cash ||
        award.debtor != g.guarantor || award.creditor != holder then throw .caseMismatch
    if asOf.before award.assessedAt || award.throughDay != asOf.day then throw .penaltyTerms
    let parts := award.decision.compensation award.damagesRule delayLoss
    if ← (s.releases.keepsAccrued award.assessedAt asOf).mapError (fun why => Issue.file (.release why)) then
      sanction := parts.penalty
      damagesAbove := parts.damages
  let gross := interest + sanction + damagesAbove + otherLoss
  let limit ← if gross = 0 || e.conduct = .intentional || e.conduct = .absenceNotProvedInCourt then
    pure LiabilityLimit.ordinary else limitFor f s p asOf (if e.penalty.isSome then none else firstBreach)
  settle f p e asOf s performance interest sanction delayLoss damagesAbove otherLoss limit

end Obligations.IndependentGuarantee.GuarantorLiability
