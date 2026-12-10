import Obligations.Damages
import Obligations.ContractPosition

namespace Obligations.Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Item Act : Type}

inductive SourceIssue (Key : Type) where
  | contract (why : ContractTransfer.Issue)
  | damages (why : Issue Key)
  | identity | history | condition | pluralDebtors | subsequentTransfer
  deriving DecidableEq

/-- Просрочка работы на начало первого дня после истечения срока. При
последующем исполнении эта историческая запись сохраняется. Юридические
основания освобождения относятся к конкретному эпизоду и должнику. -/
def workDelay [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (c : ContractTransfer.Case Key Party Act) (duty episode : Key) (cut asOf : Moment)
    (responsibility : Ref Key Party → Penalty.Liability) : Except (SourceIssue Key) (Option (Breach Key Party)) := do
  let some line := c.source.duties.find? (·.source.claim.id == duty) | throw .identity
  if line.source.claim.monetary then throw .identity
  let now ← (c.statement cut asOf).mapError SourceIssue.contract
  let ex := line.source.exercise
  let .determined window := ex.maturity.schedule ex.calendar cut.day | return none
  let stamp : Moment := ⟨window.last+1,0⟩
  if cut.before stamp then return none
  if !line.source.time.before stamp then throw .history
  if let some cond := ex.condition then
    match cond.status cut.day with
    | .failed | .waiting => return none
    | .evidenceMissing => throw .condition
    | .met day => if window.last < day then throw .condition
  -- Исполнение в первый день просрочки погасит работу, но сам факт
  -- пропуска предыдущего дня сохраняется. Берём остаток перед его проводками.
  let thenState ← (c.statement stamp asOf).mapError SourceIssue.contract
  let some w := thenState.duties.find? (·.id == duty) | throw .identity
  if w.remaining == 0 && !w.credited.any (fun entry => entry.1 == stamp && entry.2 > 0) then return none
  if thenState.decision.disposition == some stamp && thenState.decision.moves duty then throw .subsequentTransfer
  let who ← match w.mode with
    | some .originalOnly => pure c.source.leaving
    | some .replacement => pure c.agreement.ref.incoming
    | _ => throw SourceIssue.pluralDebtors
  let some current := now.duties.find? (·.id == duty) | throw .identity
  if w.mode != current.mode then throw .subsequentTransfer
  let r := Ref.mk c.source.contract duty episode who c.source.counterparty stamp
  return some ⟨r,responsibility r⟩

def workAward [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : ContractTransfer.Case Key Party Item) (f : File Key Party) (cut asOf : Moment)
    (responsibility : Ref Key Party → Penalty.Liability) (pay : Key → Nat → Act) := do
  if f.ref.contract != c.source.contract then throw SourceIssue.identity
  let event ← workDelay c f.ref.duty f.ref.episode cut asOf responsibility
  (f.award event cut asOf pay).mapError SourceIssue.damages

/-- Период фактического действия или установленной реальной угрозы.
Конец исключается. Для совершившегося разового акта вред оценивается
самостоятельно, даже если пресекать уже нечего. -/
structure Conduct (Key Party Act : Type) where
  id : Key
  actor : Party
  act : Act
  start : Moment
  ended : Option Moment := none
  established : Evidence

structure Restraint (Key Party Act : Type) where
  contract : Key
  id : Key
  duty : Obligation Party Act
  start : Moment
  ends : Option Moment := none
  completeThrough : Moment
  acts : List (Conduct Key Party Act) := []
  threats : List (Conduct Key Party Act) := []
  /-- Правовая оценка возможности пресечения с учётом существа обязательства. -/
  canEnjoin : Evidence

private def Restraint.check (r : Restraint Key Party Act) (cut asOf : Moment) : Except (Issue Key) Act := do
  if asOf.before cut || r.ends.any (·.before r.start) then throw .chronology
  if r.completeThrough.before cut then throw .incomplete
  let .refrain act := r.duty.content | throw .scope
  return act

private def Restraint.live (r : Restraint Key Party Act) (t : Moment) :=
  !t.before r.start && !r.ends.any (fun last => !t.before last)

def Restraint.injunction [DecidableEq Party] [DecidableEq Act] (r : Restraint Key Party Act) (cut asOf : Moment) :
    Except (Issue Key) (Option (Obligation Party Act)) := do
  let act ← r.check cut asOf
  if !r.live cut then return none
  let mut certain := false
  let mut uncertain := false
  for row in r.acts ++ r.threats do
    if row.actor != r.duty.debtor || row.act != act || cut.before row.start then continue
    if row.ended.any (·.before row.start) then throw .chronology
    if row.ended.any (fun e => !cut.before e) then continue
    match row.established.atTime asOf with
    | some true => certain := true
    | none => uncertain := true
    | _ => pure ()
  if !certain && !uncertain then return none
  if r.canEnjoin.atTime asOf == some false then return none
  if !certain || r.canEnjoin.atTime asOf == none then throw (.factNeeded r.id)
  return some r.duty

def Restraint.breach [DecidableEq Key] [DecidableEq Party] [DecidableEq Act] (r : Restraint Key Party Act)
    (episode : Key) (cut asOf : Moment) (liability : Penalty.Liability) : Except (Issue Key) (Option (Breach Key Party)) := do
  let act ← r.check cut asOf
  let rows := r.acts.filter (fun x => x.id == episode && x.actor == r.duty.debtor && x.act == act && !cut.before x.start)
  match rows with
  | [] => return none
  | [x] =>
    if x.ended.any (·.before x.start) then throw .chronology
    let stamp := ClaimTransfer.Future.later r.start x.start
    if !r.live stamp || cut.before stamp || (x.start.before r.start && x.ended.any (fun e => !stamp.before e)) then return none
    let some yes := x.established.atTime asOf | throw (.factNeeded episode)
    if !yes then return none
    return some ⟨⟨r.contract,r.id,episode,r.duty.debtor,r.duty.creditor,stamp⟩,liability⟩
  | _ => throw (.conflictingEntry episode)

end Obligations.Damages
