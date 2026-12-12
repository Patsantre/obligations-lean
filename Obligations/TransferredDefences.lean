import Obligations.SuccessiveNotice

/-! Сарбаш, гл. 4, § 5, с. 221–222. Сохранение основания возражения
при уступке. Для поздней редакции ст. 386 отдельно проверяем, сообщили
ли известное основание новому кредитору и дали ли ознакомиться с ним. -/
namespace Obligations.ClaimTransfer.Defences
open Surety (Moment)
variable {Key Party Item : Type}

inductive Seat (Key : Type) where
  | original | acquired (deal : Key)
  deriving DecidableEq

/-- arisen — момент возникновения основания по исходному обязательству.
Момент обнаружения и возможность подтвердить юридический состав заданы отдельно. -/
structure Ground (Key Party : Type) where
  id : Key
  right : Key
  debtor : Party
  fromSeat : Seat Key
  former : Party
  arisen : Moment
  /-- Установленная дата, когда должник узнал об основании. none означает,
  что к дате оценки оно ему ещё не известно. -/
  learned : Option Moment
  established : Bool := true

inductive Act where | report | offerInspection deriving DecidableEq

structure Communication (Key Party : Type) where
  right : Key
  ground : Key
  fromParty : Party
  toParty : Party
  action : Act
  received : Moment
  deriving DecidableEq

/-- Последний момент разумного срока установлен по конкретному уведомлению
и основанию, с учётом того, когда должник узнал об основании. -/
structure Deadline (Key : Type) where
  right : Key
  ground : Key
  deal : Key
  noticeAt : Moment
  last : Moment
  deriving DecidableEq

/-- После предварительного сообщения установлено, когда должник иначе
узнал или должен был узнать о совершившемся переходе (п. 25 Пленума № 54).
Это отдельная граница для противопоставимости, а не доставка уведомления. -/
structure Awareness (Key Party : Type) where
  right : Key
  deal : Key
  debtor : Party
  learnedOfCompletion : Moment

structure Record (Key Party : Type) where
  communications : List (Communication Key Party) := []
  /-- До этой отметки установлена полнота сведений о сообщениях
  и возможности ознакомиться. Нужна для вывода о пропуске срока. -/
  communicationsCompleteThrough : Option Moment := none
  deadlines : List (Deadline Key) := []
  awareness : List (Awareness Key Party) := []

inductive Outcome where
  | own | preserved | laterGround | disclosureLost | notEstablished | wrongClaim | noTitle
  deriving DecidableEq

inductive Problem where
  | transfer (why : Issue) | chronology | delivery | reasonableTime | conflictingDeadlines | disclosureEvidence
  | accrualPeriod | interestBase | rate
  deriving DecidableEq

private def earlier (a b : Moment) := if a.before b then a else b
private def later (a b : Moment) := if a.before b then b else a

/-- Момент на границе включён. Обнаружение скрытого недостатка и
предъявление возражения могут последовать после этой границы. -/
def survives (arisen : Moment) (boundary : Option Moment) :=
  !boundary.any (fun limit => limit.before arisen)

theorem aroseAtBoundary (when : Moment) : survives when (some when) = true := by
  simp [survives,Option.any,Moment.before]

/-- Более поздняя доставка не лишает должника основания, уже
существовавшего при более ранней доставке. -/
theorem survivesLaterNotice (ground first second : Moment)
    (eligible : survives ground (some first) = true) (ordered : second.before first = false) :
    survives ground (some second) = true := by
  simp [survives,Option.any,Moment.before] at *
  omega

structure Arrival (Key Party : Type) where
  move : Proposal Key Party
  rank : Nat
  time : Moment
  certain : Bool
  formal : Bool

def arrivals [DecidableEq Key] [DecidableEq Party] (chain : Series Key Party Item)
    (suffix : List (Stage Key Party)) (file : Record Key Party) (cut : Moment) :
    Except Problem (List (Arrival Key Party)) := do
  let mut seen := []
  for (i,stage) in suffix.enum do
    let p := stage.proposal
    for n in chain.base.notices do
      let state ← (n.state p cut).mapError Problem.transfer
      if state = .absent then continue
      match n.delivery with
      | .received t | .deemed t =>
        seen := ⟨p,i,later t p.move.effective,true,true⟩ :: seen
      | .unproved =>
        let earliest := later n.sent p.move.effective
        let possible ← ({n with delivery := .received earliest} : Notice Key Party).state p cut |>.mapError Problem.transfer
        if possible != .absent then seen := ⟨p,i,earliest,false,true⟩ :: seen
      | .notDelivered => pure ()
    for a in file.awareness do
      if a.right = p.move.right && a.deal = p.id && a.debtor = p.move.debtor &&
          !cut.before a.learnedOfCompletion then
        if a.learnedOfCompletion.before p.move.effective then throw .chronology
        for n in chain.base.notices do
          match n.delivery with
          | .received t | .deemed t =>
            if (t.before p.move.effective || !n.reportsCompletedTransfer) && !a.learnedOfCompletion.before t then
              let state ← ({n with clearFutureDate := true} : Notice Key Party).state p a.learnedOfCompletion
                |>.mapError Problem.transfer
              if state != .absent then seen := ⟨p,i,a.learnedOfCompletion,true,false⟩ :: seen
          | _ => pure ()
  return seen

def firstNotice (dates : List Moment) :=
  dates.foldl (fun o t => some (o.elim t (earlier t))) none

theorem survivesFirstNotice (arisen : Moment) (dates : List Moment) :
    survives arisen (firstNotice dates) = true ↔ ∀ d ∈ dates, d.before arisen = false := by
  have step (prior : Option Moment) (t : Moment) :
      survives arisen (some (prior.elim t (earlier t))) = true ↔
      survives arisen prior = true ∧ t.before arisen = false := by
    cases prior with
    | none => simp [survives,Option.elim,Option.any]
    | some p =>
      simp only [Option.elim,earlier]
      split <;> simp_all [survives,Option.any,Moment.before] <;> omega
  have fold (xs : List Moment) (prior : Option Moment) :
      survives arisen (xs.foldl (fun o t => some (o.elim t (earlier t))) prior) = true ↔
      survives arisen prior = true ∧ ∀ d ∈ xs, d.before arisen = false := by
    induction xs generalizing prior with
    | nil => simp
    | cons t xs ih =>
      rw [List.foldl_cons,ih,step]
      simp [and_assoc]
  simpa [firstNotice,survives,Option.any] using fold dates none

def earliestTime (xs : List (Arrival Key Party)) := firstNotice (xs.map Arrival.time)

/-- Первая граница для основания, возникшего у первоначального кредитора.
Вторая дата учитывает также возможную, пока недоказанную доставку. -/
structure NoticeDates where
  certain : Option Moment
  earliestPossible : Option Moment

/-- Проверка давности возникновения основания. Исход о сохранении здесь
означает допуск к дальнейшему рассмотрению возражения. -/
def NoticeDates.admits (d : NoticeDates) (arisen : Moment) : Except Problem Bool :=
  if !survives arisen d.certain then .ok false
  else if !survives arisen d.earliestPossible then .error .delivery
  else .ok true

def originalNoticeDates [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (file : Record Key Party := {}) :
    Except Problem NoticeDates := do
  let steps ← (chain.transfersAt cut).mapError Problem.transfer
  let stamps ← arrivals chain steps file cut
  return ⟨earliestTime (stamps.filter Arrival.certain),earliestTime stamps⟩

/-- Все даты из той же выписки, по которой исчисляются границы возражений.
Промежуточные кандидаты существенны для совместной оценки нескольких оснований. -/
def originalNoticeLists [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (file : Record Key Party := {}) :
    Except Problem (List Moment × List Moment) := do
  let steps ← (chain.transfersAt cut).mapError Problem.transfer
  let stamps ← arrivals chain steps file cut
  return ((stamps.filter Arrival.certain).map Arrival.time,stamps.map Arrival.time)

/-- Фиксированные даты и отдельная нижняя граница для каждого
неподтверждённого сообщения, допущенного при чтении выписки. -/
def originalNoticeWindows [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (file : Record Key Party := {}) :
    Except Problem (List Moment × List Moment) := do
  let steps ← (chain.transfersAt cut).mapError Problem.transfer
  let stamps ← arrivals chain steps file cut
  return ((stamps.filter Arrival.certain).map Arrival.time,(stamps.filter (fun a => !a.certain)).map Arrival.time)

/-- Обе публичные выписки одинаково учитывают каждую дату, способную
исключить основание. Порядок обхода документов несущественен. -/
theorem windows_dates [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (file : Record Key Party)
    (docs : List Moment × List Moment) (read : originalNoticeWindows chain cut file = .ok docs) :
    ∃ dates, originalNoticeDates chain cut file = .ok dates ∧
      ∀ g, survives g dates.certain = survives g (firstNotice docs.1) ∧
        survives g dates.earliestPossible = survives g (firstNotice (docs.1 ++ docs.2)) := by
  cases steps : chain.transfersAt cut with
  | error => simp [originalNoticeWindows,steps,Except.mapError,bind,Except.bind] at read
  | ok ss =>
    cases seen : arrivals chain ss file cut with
    | error => simp [originalNoticeWindows,steps,seen,Except.mapError,bind,Except.bind] at read
    | ok xs =>
      simp [originalNoticeWindows,steps,seen,Except.mapError,bind,Except.bind,pure,Except.pure] at read
      subst docs
      refine ⟨⟨earliestTime (xs.filter Arrival.certain), earliestTime xs⟩,by simp [originalNoticeDates,steps,seen,Except.mapError,bind,Except.bind,pure,Except.pure],?_⟩
      intro g
      refine ⟨rfl,Bool.eq_iff_iff.mpr ?_⟩
      simp only [earliestTime,survivesFirstNotice]
      let fixed := xs.filter Arrival.certain
      let optional := xs.filter (fun a => !a.certain)
      have mem (d : Moment) : d ∈ fixed.map Arrival.time ++ optional.map Arrival.time ↔ d ∈ xs.map Arrival.time := by
        have append (a b : List Moment) : d ∈ a ++ b ↔ d ∈ a ∨ d ∈ b := by
          induction a with
          | nil => simp
          | cons x a ih => simp [List.mem_cons,ih,or_assoc]
        rw [append]
        constructor
        · rintro (h | h) <;> obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h <;>
            exact List.mem_map_of_mem _ (List.mem_filter.mp hx).1
        · intro h
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
          cases b : x.certain with
          | true => exact Or.inl (List.mem_map_of_mem _ (List.mem_filter.mpr ⟨hx,b⟩))
          | false => exact Or.inr (List.mem_map_of_mem _ (List.mem_filter.mpr ⟨hx,by simp [b]⟩))
      exact ⟨fun h d hd => h d ((mem d).mp hd),fun h d hd => h d ((mem d).mpr hd)⟩

theorem noticeLists_dates [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (file : Record Key Party) :
    (originalNoticeLists chain cut file).map (fun lists =>
      NoticeDates.mk (firstNotice lists.1) (firstNotice lists.2)) = originalNoticeDates chain cut file := by
  cases steps : chain.transfersAt cut with
  | error => simp [originalNoticeLists,originalNoticeDates,steps,Except.mapError,bind,Except.bind,Except.map]
  | ok ss => cases seen : arrivals chain ss file cut <;>
      simp [originalNoticeLists,originalNoticeDates,steps,seen,earliestTime,Except.mapError,bind,Except.bind,
        pure,Except.pure,Except.map]

/-- В любом принятом деле подтверждённые даты образуют подсписок
возможных в смысле включения; обе границы рассчитаны из тех же записей. -/
theorem originalDatesWitness [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (r : Record Key Party) (dates : NoticeDates)
    (ok : originalNoticeDates chain cut r = .ok dates) :
    ∃ certain possible : List Moment, (∀ t ∈ certain, t ∈ possible) ∧
      dates.certain = firstNotice certain ∧ dates.earliestPossible = firstNotice possible := by
  cases steps : chain.transfersAt cut with
  | error err => simp [originalNoticeDates,steps,Except.mapError,bind,Except.bind] at ok
  | ok ss =>
    cases seen : arrivals chain ss r cut with
    | error err => simp [originalNoticeDates,steps,seen,Except.mapError,bind,Except.bind] at ok
    | ok xs =>
      simp [originalNoticeDates,steps,seen,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
      cases ok
      refine ⟨(xs.filter Arrival.certain).map Arrival.time,xs.map Arrival.time,?_,rfl,rfl⟩
      intro t ht
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
      exact List.mem_map_of_mem _ (List.mem_filter.mp mem).1

private def met [DecidableEq Key] [DecidableEq Party] (r : Record Key Party)
    (g : Ground Key Party) (who : Party) (action : Act) (known byTime : Moment) : Bool :=
  r.communications.any fun c => c.right = g.right && c.ground = g.id && c.fromParty = g.debtor &&
    c.toParty = who && c.action = action && !c.received.before known && !byTime.before c.received

/-- Проверка одного периода, когда этот цессионарий был последним названным
кредитором. При замене адресата проверяем, истекал ли срок до этой замены. -/
private def disclosure [DecidableEq Key] [DecidableEq Party] (r : Record Key Party)
    (g : Ground Key Party) (a : Arrival Key Party) (known endTime : Moment) :
    Except Problem Bool := do
  let start := later known a.time
  if !start.before endTime then return true
  let provided := fun byTime => met r g a.move.move.toParty .report known byTime &&
    met r g a.move.move.toParty .offerInspection known byTime
  if provided start then return true
  let limits := ((r.deadlines.filter (fun d => d.right = g.right && d.ground = g.id &&
    d.deal = a.move.id && d.noticeAt = a.time)).map Deadline.last).eraseDups
  match limits with
  | [last] =>
    if last.before start then throw .chronology
    if !last.before endTime then return true
    if provided last then return true
    if r.communicationsCompleteThrough.any (fun t => !t.before last) then return false
    throw .disclosureEvidence
  | [] => throw .reasonableTime
  | _ => throw .conflictingDeadlines

/-- Возражение против требования обладателя прослеживаемой доли на cut.
Собственное поведение нынешнего кредитора квалифицируется непосредственно. -/
def assess [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (g : Ground Key Party) (claimant : Party) (cut : Moment) (r : Record Key Party := {}) :
    Except Problem Outcome := do
  let c := chain.base.claim
  if g.right != c.id || g.debtor != c.debtor then return .wrongClaim
  let steps ← (chain.transfersAt cut).mapError Problem.transfer
  let holder := (steps.getLast?.map (fun s => s.proposal.move.toParty)).getD c.creditor
  if holder != claimant then return .noTitle
  let suffix ← match g.fromSeat with
    | .original =>
      if g.former != c.creditor then return .wrongClaim
      pure steps
    | .acquired deal =>
      let remaining := steps.dropWhile (fun s => s.proposal.id != deal)
      let s :: rest := remaining | return .wrongClaim
      if g.former != s.proposal.move.toParty || g.arisen.before s.proposal.move.effective then return .wrongClaim
      pure rest
  if !g.established || cut.before g.arisen then return .notEstablished
  if g.learned.any (·.before g.arisen) then throw .chronology
  if suffix.isEmpty then return .own
  let stamps ← arrivals chain suffix r cut
  let known := stamps.filter Arrival.certain
  let dates : NoticeDates := ⟨earliestTime known,earliestTime stamps⟩
  if !(← dates.admits g.arisen) then return .laterGround
  let some learned := g.learned | return .preserved
  if cut.before learned then return .preserved
  let edition := fun (p : Proposal Key Party) =>
    let entry := chain.subsequent.find? (fun e => e.proposal.id = p.id)
    ((entry.bind NextTransfer.terms).getD chain.base.terms).edition
  let formal := known.filter Arrival.formal
  -- При спорной дате юридически значимой доставки может измениться как
  -- адресат раскрытия, так и время, которым он располагал.
  if suffix.any (fun s => edition s.proposal = .sinceJune2018) then
    for x in stamps.filter (fun n => !n.certain) do
      unless formal.any (fun y => y.rank ≥ x.rank && !x.time.before y.time) do throw .delivery
  let mut unresolved : Option Problem := none
  for (i,s) in suffix.enum do
    if edition s.proposal = .book2016 then continue
    let some start := earliestTime (formal.filter (·.rank == i)) | continue
    let stop := earliestTime (formal.filter (fun n => n.rank > i))
    if stop.any (fun t => !start.before t) then continue
    match disclosure r g ⟨s.proposal,i,start,true,true⟩ learned (stop.getD cut) with
    | .ok false => return .disclosureLost
    | .ok true => pure ()
    | .error e => unresolved := some e
  if let some e := unresolved then throw e
  return .preserved

/-- Основание возникло у первоначального кредитора и ещё не обнаружено
должником. Для этого случая публичное решение точно воспроизводит
проверку дат, включая неопределённость доставки. -/
theorem originalUndiscovered [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (g : Ground Key Party) (claimant : Party)
    (cut : Moment) (r : Record Key Party) (steps : List (Stage Key Party))
    (right : g.right = chain.base.claim.id) (debtor : g.debtor = chain.base.claim.debtor)
    (title : chain.transfersAt cut = .ok steps) (transferred : steps.isEmpty = false)
    (holder : (steps.getLast?.map (fun s => s.proposal.move.toParty)).getD chain.base.claim.creditor = claimant)
    (seat : g.fromSeat = .original) (former : g.former = chain.base.claim.creditor)
    (known : g.established = true) (existsAt : cut.before g.arisen = false) (undiscovered : g.learned = none) :
    assess chain g claimant cut r = (do
      let dates ← originalNoticeDates chain cut r
      let admitted ← dates.admits g.arisen
      return if admitted then .preserved else .laterGround) := by
  cases stamps : arrivals chain steps r cut with
  | error err =>
    simp [assess,originalNoticeDates,right,debtor,title,transferred,holder,seat,former,known,existsAt,
      undiscovered,stamps,bind,Except.bind,Except.mapError,pure,Except.pure,Option.any]
  | ok events =>
    let dates : NoticeDates := ⟨earliestTime (events.filter Arrival.certain),earliestTime events⟩
    cases decision : dates.admits g.arisen with
    | error err =>
      simp only [dates] at decision
      simp [assess,originalNoticeDates,right,debtor,title,transferred,holder,seat,former,known,existsAt,
        undiscovered,stamps,decision,bind,Except.bind,Except.mapError,pure,Except.pure,Option.any]
    | ok b =>
      simp only [dates] at decision
      cases b <;>
        simp_all [assess,originalNoticeDates,bind,Except.bind,Except.mapError,pure,Except.pure,Option.any]

end Obligations.ClaimTransfer.Defences
