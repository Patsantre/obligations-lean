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

private structure Arrival (Key Party : Type) where
  move : Proposal Key Party
  rank : Nat
  time : Moment
  certain : Bool
  formal : Bool

private def arrivals [DecidableEq Key] [DecidableEq Party] (chain : Series Key Party Item)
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

private def earliestTime (xs : List (Arrival Key Party)) :=
  (xs.map Arrival.time).foldl (fun o t => some (o.elim t (earlier t))) none

/-- Первая граница для основания, возникшего у первоначального кредитора.
Вторая дата учитывает также возможную, пока недоказанную доставку. -/
structure NoticeDates where
  certain : Option Moment
  earliestPossible : Option Moment

def originalNoticeDates [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (chain : Series Key Party Item) (cut : Moment) (file : Record Key Party := {}) :
    Except Problem NoticeDates := do
  let steps ← (chain.transfersAt cut).mapError Problem.transfer
  let stamps ← arrivals chain steps file cut
  return ⟨earliestTime (stamps.filter Arrival.certain),earliestTime stamps⟩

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
  if !survives g.arisen (earliestTime known) then return .laterGround
  if !survives g.arisen (earliestTime stamps) then throw .delivery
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

end Obligations.ClaimTransfer.Defences
