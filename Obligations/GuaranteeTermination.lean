import Obligations.GuarantorLiability

/-! Сарбаш, гл. 3, § 23, с. 193–195. Прекращение гарантии, судьба
предъявленного требования и уведомление принципала. -/
namespace Obligations.IndependentGuarantee.Termination
open Variation
variable {Key Party : Type}

inductive Ground where | statutory (basis : Release.Basis) | other deriving DecidableEq
structure Fact where
  ground : Ground
  time : Commencement.Stamp
  deriving DecidableEq

/-- Дата без времени внутри дня не задаёт очерёдности двух событий этого дня. -/
def Fact.before (a b : Fact) : Bool :=
  if a.time.day != b.time.day then a.time.day < b.time.day else
    match a.time.ordinal,b.time.ordinal with
    | some x,some y => x < y
    | _,_ => false

def expiry (last : Nat) (asOf : Moment) : Option Fact :=
  if last < asOf.day then some ⟨.statutory .expired,.exact ⟨last+1,0⟩⟩ else none

theorem expiryAfterLastDay (last h : Nat) :
    expiry last ⟨last,h⟩ = none ∧
    expiry last ⟨last+1,0⟩ = some ⟨.statutory .expired,.exact ⟨last+1,0⟩⟩ := by simp [expiry]

inductive Access where | awaitingStart | noEffectiveWindow | accepting | pastFilingHour | closed deriving DecidableEq
structure Report (Key Party : Type) where
  instrument : Key
  guarantor : Party
  principal : Party
  asOf : Moment
  newDemands : Access
  /-- Все подтверждённые события, включая погашение своевременного
  требования после окончания срока для новых предъявлений. -/
  events : List Fact
  /-- Несколько кандидатов возможны при совпадении или неизвестном порядке. -/
  first : List Fact
  documentBack : Bool
  pending : List (Release.Pending Key Party)

def firstEvents (events : List Fact) := events.filter (fun e => !events.any (·.before e))

def accessAt (events : List Fact) (missedWindow pastFilingHour opened : Bool) : Access :=
  if !events.isEmpty then .closed else if missedWindow then .noEffectiveWindow else
    if pastFilingHour then .pastFilingHour else if opened then .accepting else .awaitingStart

def inspect [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (asOf : Moment) :
    Except Variation.Error (Report Key Party) := do
  let s ← f.stateAt asOf
  let g := s.initial
  match g.subject with
  | .money _ => pure ()
  | _ => if !f.caseData.ordinaryNoncashRules then throw (.source .performanceNeedsAdaptation)
  let opened ← f.opening (.atMoment asOf)
  let mut facts := s.releases.ends.map (fun e => (⟨.statutory e.basis,.exact e.atTime⟩ : Fact))
  if let some satisfied ← f.satisfiedAt s asOf then facts := ⟨.statutory .paid,satisfied⟩ :: facts
  let mut pastFilingHour := false
  let mut missedWindow := false
  if let some active := s.external asOf then
    if let some w ← f.windowOf active asOf then
      pastFilingHour := w.last = asOf.day && active.presentation.lastOrdinal.any (· < asOf.withinDay)
      if let some ended := expiry w.last asOf then facts := ended :: facts
    else if let .dated last := active.validity.expiry then
      missedWindow := f.caseData.calendar.lastDay last < asOf.day
  for rev in s.revisions do
    if let .revoke := rev.change then facts := ⟨.other,.exact rev.atTime⟩ :: facts
  if let some d := f.caseData.dischargedOn.filter (· ≤ asOf.day) then facts := ⟨.other,⟨d,none⟩⟩ :: facts
  let events := facts.eraseDups
  let first := firstEvents events
  let access := accessAt events missedWindow pastFilingHour opened.isSome
  return ⟨g.id,g.guarantor,g.principal,asOf,access,events,first,s.releases.documentBack,s.releases.pending⟩

structure Position (Key Party : Type) where
  guarantee : Report Key Party
  presentation : Presentation.Assessment Key
  outstanding : Option (Obligation Party (Transfer Key))

def position [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (demand : Key) (asOf : Moment) :
    Except Variation.Error (Position Key Party) := do
  return ⟨← inspect f asOf,← f.filingStatus demand asOf,← f.claimFiling demand asOf⟩

structure Knowledge (Key Party : Type) where
  instrument : Key
  bank : Party
  /-- Установленная осведомлённость о состоявшемся прекращении. Когда
  основание известно, его можно сопоставить с конкретным событием. -/
  basis : Option Release.Basis
  atTime : Moment
  /-- Для подневного события отдельно установлен порядок в тот же день. -/
  afterEvent : Option Bool := none

structure Notice (Key Party : Type) where
  instrument : Key
  sender : Party
  recipient : Party
  sent : Moment
  delivered : Option Moment
  statesTermination : Bool := true
  /-- Установлена очерёдность отправки и самого прекращения за один день. -/
  afterEvent : Option Bool := none

inductive Information (Key : Type) where | termination (instrument : Key) deriving DecidableEq

inductive Service (Key Party : Type) where
  | noStatutoryEvent | basisUncertain | knowledgeUnproved
  | due (duty : Obligation Party (Information Key)) (known : Moment) (delivered : Option Moment)
    (timing : Examination.Promptness)

private def learned (facts : List Fact) (t : Moment) (order : Option Bool) : Option Bool :=
  let values := facts.map fun f =>
    if f.time.day != t.day then some (decide (f.time.day < t.day))
    else match f.time.ordinal with | some h => some (decide (h ≤ t.withinDay)) | none => order
  if values.contains (some true) then some true else if values.contains none then none else some false

private def earliest (prior : Option Moment) (t : Moment) :=
  some (prior.elim t (fun earlier => if t.before earlier then t else earlier))

/-- По п. 3 ст. 378 достаточно сообщить сам факт прекращения. Извещение
о предъявлении требования или приостановлении не заменяет это сообщение. -/
def Report.notice [DecidableEq Key] [DecidableEq Party] (r : Report Key Party)
    (knowledge : List (Knowledge Key Party)) (notices : List (Notice Key Party))
    (latestImmediate : Option Moment := none) : Except Variation.Error (Service Key Party) := do
  let valid := r.events.filter (fun f => f.ground != .other)
  if valid.isEmpty || r.first.all (fun f => f.ground = .other) then return .noStatutoryEvent
  if r.first.any (fun f => f.ground = .other) then return .basisUncertain
  let mut known := none
  let mut delivery := none
  let mut uncertain := []
  for k in knowledge do
    if k.instrument != r.instrument || k.bank != r.guarantor || !byTime k.atTime r.asOf then continue
    let pertinent := valid.filter (fun f => k.basis.all (fun b => f.ground = .statutory b))
    match learned pertinent k.atTime k.afterEvent with
    | some true => known := earliest known k.atTime
    | none => uncertain := k.atTime :: uncertain
    | _ => pure ()
  let sent := notices.filter (fun n => n.instrument = r.instrument && n.sender = r.guarantor &&
    n.statesTermination && byTime n.sent r.asOf)
  for n in sent do
    if n.delivered.any (·.before n.sent) then throw .chronology
    match learned valid n.sent n.afterEvent with
    | some true => known := earliest known n.sent
    | none => uncertain := n.sent :: uncertain
    | _ => pure ()
  for n in sent do
    if n.recipient != r.principal then continue
    let relation := learned valid n.sent n.afterEvent
    if known.any (fun t => byTime t n.sent) && relation = some false then throw .chronology
    if known.any (fun t => byTime t n.sent) || relation = some true then
      if let some t := n.delivered.filter (fun atTime => byTime atTime r.asOf) then delivery := earliest delivery t
  if uncertain.any (fun t => known.all t.before) then return .basisUncertain
  let some t := known | return .knowledgeUnproved
  if latestImmediate.any (·.before t) then throw .chronology
  return .due ⟨r.guarantor,r.principal,.perform (.termination r.instrument)⟩ t delivery
    (Examination.promptnessFrom t delivery r.asOf latestImmediate)

end Obligations.IndependentGuarantee.Termination
