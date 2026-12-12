import Obligations.Delay

namespace Obligations.Delay
open Damages
open Surety (Moment)
open Subsidiary (Portion)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act : Type}

private def allUnits (b : Bounds) (n : Nat) : Option Bool :=
  if n == 0 || b.possible < n then some false else if b.certain == n then some true else none

/-- С какого момента вся указанная делимая часть была в просрочке и
сохранялось ли это состояние непосредственно до случайной невозможности.
Проверяются все границы изменений, включая устранённые к дате утраты препятствия. -/
def Case.continuouslyLate [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (part : Portion) (start loss asOf : Moment) : Except (Issue Key) (Option Bool) := do
  if asOf.before loss then throw .chronology
  if !start.before loss then return some false
  let b := c.schedule
  let changes := (b.due ++ b.paid).map Entry.when ++ (c.ends.filter (·.ref == b.ref)).map (·.when) ++ c.barriers.filterMap (fun x =>
    if x.ref == b.ref then some x.starts else none) ++ c.barriers.bind (fun x =>
    if x.ref == b.ref then x.endings.map Prod.fst else []) ++ c.interruptions.bind (fun x => x.starts :: x.resumes.toList)
  let n := part.hi-part.lo
  let mut findings := []
  for time in (start :: changes.filter (fun t => !t.before start && t.before loss)).eraseDups do
    let p ← c.position part time asOf
    findings := allUnits p.debtorDelay n :: findings
  let last ← c.position part loss asOf .beforeEvent
  return together (allUnits last.debtorDelay n :: findings)

inductive Cause where
  | delay (when : Moment)
  | accidentalImpossibility (alreadyLate lost : Moment) (accidental impossible : Evidence)
  deriving DecidableEq

def Cause.when : Cause → Moment
  | .delay t | .accidentalImpossibility _ t .. => t

private def liability : Penalty.Liability → Option Bool
  | .liable => some true | .excused => some false | .unknown => none

def Case.covers [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (fault : Responsibility.Case Key Party) (part : Portion) (cause : Cause) (asOf : Moment) :
    Except (Issue Key) (Option Bool) := do
  if c.schedule.ref != fault.ref then throw .scope
  match cause with
  | .delay t =>
    let p ← c.position part t asOf
    return together [allUnits p.debtorDelay (part.hi-part.lo),liability (fault.decide t asOf).liability]
  | .accidentalImpossibility start lost accident impossible =>
    let ongoing ← c.continuouslyLate part start lost asOf
    -- Квалификация самой просрочки устанавливается до утраты вещи.
    return together [ongoing,accident.atTime asOf,impossible.atTime asOf,liability (fault.decide start asOf).liability]

/-- Один и тот же убыток может иметь несколько обоснований, но остаётся
одной статьёй в общем расчёте. Связь с этим основанием устанавливается отдельно. -/
inductive Subject (Key : Type) where | head (id : Key) | income | sanction deriving DecidableEq

structure Link (Key : Type) where
  subject : Subject Key
  part : Portion
  cause : Cause
  caused : Evidence

private def Case.forSubject [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (fault : Responsibility.Case Key Party) (links : List (Link Key)) (target : Subject Key)
    (arose asOf : Moment) : Except (Issue Key) (Option Bool) := do
  let selected := links.filter (·.subject == target)
  if selected.isEmpty then throw .scope
  let mut openProof := false
  let mut confirmed := false
  for x in selected do
    if x.caused.atTime asOf == some false then continue
    if arose.before x.cause.when then throw .chronology
    let yes := together [x.caused.atTime asOf,← c.covers fault x.part x.cause asOf]
    if yes == some true then confirmed := true
    if yes.isNone then openProof := true
  return if confirmed then some true else if openProof then none else some false

private def evidenceAt (x : Option Bool) (known : Moment) : Evidence :=
  x.elim .pending (fun b => .decided b known)

/-- Обе части п. 1 ст. 405 проходят через тот же реестр возмещений,
оценку причинной связи и пределы убытков. -/
def Case.debtorAward [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (fault : Responsibility.Case Key Party) (f : File Key Party) (links : List (Link Key))
    (cut asOf : Moment) (pay : Key → Nat → Act) : Except (Issue Key) (Award Party Act) := do
  if c.schedule.ref != f.ref then throw .scope
  if c.schedule.completeThrough.before cut then throw .incomplete
  let file ← fault.fileAt f asOf
  let mut heads := []
  let mut evidence := []
  let actualOnly := (file.limitTerms.bind (·.statute)).any (·.actualOnly)
  for h in file.heads do
    if cut.before h.arises || (actualOnly && !(h.harm matches .actual _)) || h.attributable.atTime asOf == some false then
      heads := h :: heads
    else
      let yes := together [h.attributable.atTime asOf,← c.forSubject fault links (.head h.id) h.arises asOf]
      evidence := yes :: evidence
      heads := {h with attributable := evidenceAt yes asOf} :: heads
  let mut income := file.infringerIncome
  if let some g := income then
    if !actualOnly && !cut.before g.earned && g.attributable.atTime asOf != some false then
      let yes := together [g.attributable.atTime asOf,← c.forSubject fault links .income g.earned asOf]
      evidence := yes :: evidence
      income := some {g with attributable := evidenceAt yes asOf}
  let mut penalty := file.penalty
  if let some p := penalty then
    let some yes ← c.forSubject fault links .sanction p.accruedThrough asOf | throw .penaltyEvidence
    if !yes then penalty := none else evidence := some true :: evidence
  let verdict : Penalty.Liability := if evidence.contains (some true) then .liable
    else if evidence.contains none then .unknown else .excused
  {file with heads := heads.reverse,infringerIncome := income,penalty}.award (some ⟨f.ref,verdict⟩) cut asOf pay

/-- Утрата интереса и осуществление права на отказ (ст. 405, п. 2).
Устанавливаем просрочку, сделавшую результат бесполезным, и остающееся
к уведомлению предоставление. Получение письма проверяется моделью ст. 396. -/
def Case.refusal [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (part : Portion) (delayAt : Moment) (n : PerformanceAfterLiability.Refusal Key Party) (cut asOf : Moment) :
    Except (PerformanceAfterLiability.Issue Key) Bool := do
  let r := c.schedule.ref
  if asOf.before cut then throw .chronology
  if n.target != ⟨r.contract,r.duty⟩ || n.byParty != r.creditor || n.addressedTo != r.debtor || cut.before n.effective then
    return false
  if n.effective.before delayAt then return false
  -- Повторная оценка уже внесённого отказа читает положение перед его эффектом.
  let prior := {c with ends := c.ends.filter (fun e =>
    !(e.ref == r && e.when == n.effective && e.part == part && e.reason == EndReason.effectiveRefusal))}
  let atNotice ← (prior.position part n.effective asOf).mapError PerformanceAfterLiability.Issue.damages
  let nUnits := part.hi-part.lo
  if nUnits == 0 || atNotice.outstanding < nUnits then return false
  let p ← (prior.position part delayAt asOf).mapError PerformanceAfterLiability.Issue.damages
  let late := allUnits p.debtorDelay nUnits
  if late == some false then return false
  if !(← n.proven asOf) then return false
  let some yes := late | throw .lossOfInterest
  return yes

def Case.withRefusal [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (id : Key)
    (part : Portion) (delayAt : Moment) (n : PerformanceAfterLiability.Refusal Key Party) (cut asOf : Moment) :
    Except (PerformanceAfterLiability.Issue Key) (Case Key Party) := do
  if !(← c.refusal part delayAt n cut asOf) then return c
  let ended := EndOfPerformance.mk c.schedule.ref id n.effective part .effectiveRefusal (.decided true asOf)
  if let some old := c.ends.find? (fun e => e.ref == ended.ref && e.id == id) then
    if old.when != ended.when || old.part != part || old.reason != ended.reason then
      throw (.damages (.conflictingEntry id))
    if old.established.atTime asOf == some true then return c
    return {c with ends := ended :: c.ends.filter (fun e => e.ref != ended.ref || e.id != id)}
  return {c with ends := ended :: c.ends}

/-- Применение к судьбе всей исходной обязанности по ст. 396. -/
def Case.performanceStatus [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (m : PerformanceAfterLiability.Matter Key Party Act) (delayAt cut asOf : Moment) :
    Except (PerformanceAfterLiability.Issue Key) PerformanceAfterLiability.Status := do
  let r := c.schedule.ref
  if m.file.ref != r || m.principalDuty != r.duty then throw PerformanceAfterLiability.Issue.scope
  let mut matter := m
  if let some n := m.refusal then
    match c.refusal c.whole delayAt n cut asOf with
    | .ok false => matter := {m with refusal := none}
    | .ok true => pure ()
    | .error issue =>
      match ({m with refusal := none} : PerformanceAfterLiability.Matter Key Party Act).status cut asOf with
      | .ok (.released why) => return .released why
      | .error err => throw err
      | .ok .retained => throw issue
  matter.status cut asOf

structure Excuse (Party : Type) where
  creditor : Evidence
  /-- Освобождающие обстоятельства именно для назначенного получателя. -/
  receiver : Party → Evidence
  closed : Option Moment := none

/-- Отдельное встречное требование должника. Источники перечисляют действия
кредитора или его получателей, причинившие заявленные расходы. Ни временное
освобождение кредитора от убытков, ни выплата этих убытков не погашают исходный долг. -/
def Case.creditorAward [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (episode : Key) (sources : List Key) (part : Portion) (began cut asOf : Moment)
    (why : Excuse Party) (f : File Key Party) (pay : Key → Nat → Act) : Except (Issue Key) (Award Party Act) := do
  let r := c.schedule.ref
  if f.ref != ⟨r.contract,r.duty,episode,r.creditor,r.debtor,began⟩ then throw .scope
  if asOf.before cut then throw .chronology
  if cut.before began then return ← f.award none cut asOf pay
  let closed := why.closed.filter (fun t => !t.before began && !asOf.before t)
  let known := closed.getD asOf
  let atStart ← c.position part began known
  if sources.isEmpty || sources.any (fun id => !c.barriers.any (fun x => x.ref == r && x.id == id)) then throw .scope
  let mut liable := false
  let mut uncertain := false
  for x in c.barriers do
    if x.ref != r || !sources.contains x.id then continue
    let lo := max part.lo x.part.lo
    let hi := min part.hi x.part.hi
    if hi ≤ lo then continue
    let affected ← c.position ⟨lo,hi⟩ began known
    if affected.outstanding == 0 then continue
    let active := x.status .atEvent began known
    let defence := match x.receivesAs with
      | .creditor => why.creditor.atTime known
      | .representative actor _ _ => together [why.creditor.atTime known,(why.receiver actor).atTime known]
    if active == some false || defence == some true then continue
    if active == some true && (defence == some false || closed.isSome) then liable := true
    else uncertain := true
  let duty : Penalty.Liability := if atStart.creditorDefault.possible == 0 then .excused
    else if liable then .liable else if uncertain then .unknown else .excused
  f.award (some ⟨f.ref,duty⟩) cut asOf pay

theorem no_delay_ground [DecidableEq K] [DecidableEq P] (c : Delay.Case K P)
    (fault : Responsibility.Case K P) (part : Portion) (t known : Moment) (p : Position)
    (same : c.schedule.ref = fault.ref) (atTime : c.position part t known = .ok p)
    (excluded : p.debtorDelay.possible < part.hi - part.lo) :
    c.covers fault part (.delay t) known = .ok (some false) := by
  simp [Delay.Case.covers,same,atTime,allUnits,excluded,together,bind,Except.bind,pure,Except.pure]

end Obligations.Delay
