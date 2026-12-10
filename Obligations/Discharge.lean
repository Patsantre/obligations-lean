import Obligations.DelayRemedies
import Obligations.UnilateralExercise
import Obligations.BankPayment

/-! Сарбаш, гл. 6, §§ 1–2, с. 310–315. Ключ указывает одну обязанность
внутри сделки. Эпизоды просрочки той же обязанности используют одни события
прекращения. Части нумеруются в единицах самого предмета исполнения. -/
namespace Obligations.Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)
open Damages (Issue)
variable {Key Party Act : Type}

structure Target (Key Party : Type) where
  contract : Key
  duty : Key
  debtor : Party
  creditor : Party
  deriving DecidableEq

def Target.ofRef (r : Damages.Ref Key Party) : Target Key Party := ⟨r.contract,r.duty,r.debtor,r.creditor⟩

structure Duty (Key Party : Type) where
  case : Delay.Case Key Party
  divisible : Bool

def Duty.target (d : Duty Key Party) := Target.ofRef d.case.schedule.ref

inductive Extent where | whole | part (range : Portion) deriving DecidableEq

def Duty.range (d : Duty Key Party) (extent : Extent) : Except (Issue Key) Portion :=
  let whole := d.case.whole
  let p := match extent with | .whole => whole | .part x => x
  if p.hi < p.lo || p.hi > whole.hi || (!d.divisible && p != whole) then .error .scope
  else .ok p

theorem indivisibleOnlyWhole (d : Duty Key Party) (indivisible : d.divisible = false)
    (extent : Extent) (p : Portion) (allowed : d.range extent = .ok p) : p = d.case.whole := by
  cases extent with
  | whole =>
    simp only [Duty.range] at allowed
    split at allowed <;> cases allowed
    rfl
  | part q =>
    by_cases eq : q = d.case.whole
    · subst q
      simp only [Duty.range] at allowed
      split at allowed <;> cases allowed
      rfl
    · simp [Duty.range,indivisible,eq] at allowed

inductive Source (Key : Type) where
  | code (provision : Key) | statute (provision : Key) | legalAct (provision : Key) | contract (clause : Key)
  deriving DecidableEq

inductive Ground (Key Party : Type) where
  /-- Действительное предоставление именно по этой обязанности. Принятие
  с отступлением означает принятие в счёт исполнения в установленной части. -/
  | performance (proper acceptedInDischarge : Evidence)
  | event (basis : Source Key) (applies : Evidence)
  /-- Парная запись в книге по проверенному заявлению о зачёте. -/
  | setoff (declaration : Key)
  | unilateral (basis : Source Key) (actor addressedTo : Party) (entitled effectivelyExercised : Evidence)
  deriving DecidableEq

structure Record (Key Party : Type) where
  target : Target Key Party
  id : Key
  when : Moment
  extent : Extent
  happened : Evidence
  ground : Ground Key Party
  deriving DecidableEq

def anyOf (xs : List (Option Bool)) : Option Bool :=
  if some true ∈ xs then some true else if none ∈ xs then none else some false

def finding (b : Option Bool) (asOf : Moment) : Evidence := b.elim .pending (fun v => .decided v asOf)

def Ground.applies [DecidableEq Party] (g : Ground Key Party) (d : Target Key Party) (asOf : Moment) : Option Bool :=
  match g with
  | .performance proper accepted => anyOf [proper.atTime asOf,accepted.atTime asOf]
  | .event _ applies => applies.atTime asOf
  | .setoff _ => some true
  | .unilateral source actor recipient entitled exercise =>
    let connected := (actor == d.creditor && recipient == d.debtor) || (actor == d.debtor && recipient == d.creditor)
    Delay.together [some (connected && !(source matches .legalAct _)),entitled.atTime asOf,exercise.atTime asOf]

/-- Использует установленное в гл. 2 основание права, доставку и срок
предупреждения. reference договора и стороны проверяются при применении. -/
def noticeRecord [DecidableEq Act] (a : UnilateralExercise.Agreement Party Act) (n : UnilateralExercise.Notice a)
    (terminatingAct : Act)
    (target : Target String Party) (id basis : String) (extent : Extent) (order := 0) :
    Option (Record String Party) := do
  if a.reference != target.contract || n.act != terminatingAct then none else
  let day ← a.effectiveDay n
  let origin ← a.origin n.act
  let source := if origin == .contract then Source.contract basis else .code basis
  let time : Moment := ⟨day,order⟩
  let yes := Evidence.decided true time
  return ⟨target,id,time,extent,yes,.unilateral source a.actor a.addressee yes yes⟩

/-- Перевод по верным реквизитам. Момент исполнения берётся из банковской
модели. Поручение без юридически значимого зачисления записи не создаёт. -/
def wireRecord [DecidableEq Bank] (wire : BankPayment.Wire Bank Place) (s : Sale Party Item)
    (contract duty id : Key) (offset amount order : Nat) (confirmed : Evidence) : Option (Record Key Party) := do
  let day ← wire.performanceDay
  return ⟨⟨contract,duty,s.buyer,s.seller⟩,id,⟨day,order⟩,.part ⟨offset,offset+amount⟩,
    confirmed,.performance confirmed confirmed⟩

inductive ProofKind where | receipt | endorsedOriginal | bank | carrier | registration deriving DecidableEq

/-- Документ подтверждает совершение конкретной операции. Дата самого
предоставления установлена из содержания; день выдачи документа может быть позже. -/
structure Proof (Key Party : Type) where
  target : Target Key Party
  operation : Key
  id : Key
  kind : ProofKind
  performance : Moment
  issued : Moment
  part : Portion
  /-- Подлинность, надлежащий источник и доказательственная сила для
  указанной части. Для надписи учтён возврат оригинала. -/
  authenticAndRelevant : Evidence
  deriving DecidableEq

structure Leg (Key Party : Type) where
  target : Target Key Party
  extent : Extent
  /-- Отдельный пункт для непоследовательных частей одной обязанности. -/
  entry : Option Key := none
  deriving DecidableEq

structure Pact (Key Party : Type) where
  id : Key
  left : Party
  right : Party
  effective : Moment
  leftAssented : Evidence
  rightAssented : Evidence
  lawful : Evidence
  consistentWithNature : Evidence
  legs : List (Leg Key Party)
  deriving DecidableEq

def Pact.binding (p : Pact Key Party) (asOf : Moment) := Delay.together
  [p.leftAssented.atTime asOf,p.rightAssented.atTime asOf,p.lawful.atTime asOf,p.consistentWithNature.atTime asOf]

structure Book (Key Party : Type) where
  duties : List (Duty Key Party)
  records : List (Record Key Party) := []
  proofs : List (Proof Key Party) := []
  pacts : List (Pact Key Party) := []

/-- Срез книги сохраняет для каждой обязанности проверенную границу истории. -/
def Book.throughDate (b : Book Key Party) (cut : Moment) : Book Key Party :=
  let cap := fun (d : Duty Key Party) =>
    let s := d.case.schedule
    {d with case := {d.case with schedule := {s with completeThrough := if cut.before s.completeThrough then cut else s.completeThrough}}}
  {b with duties := b.duties.map cap}

def Book.findDuty [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party) :
    Except (Issue Key) (Duty Key Party) := do
  let [d] := b.duties.filter (·.target == k) | throw .scope
  return d

def Pact.validate [DecidableEq Key] [DecidableEq Party] (p : Pact Key Party) (b : Book Key Party)
    (checkOpening := true) : Except (Issue Key) Unit := do
  if p.left == p.right || p.legs.isEmpty then throw .scope
  for leg in p.legs.eraseDups do
    let k := leg.target
    if !((k.debtor == p.left && k.creditor == p.right) || (k.creditor == p.left && k.debtor == p.right)) then throw .scope
    let d ← b.findDuty k
    if checkOpening && p.effective.before d.case.schedule.opens then throw .chronology
    if p.legs.any (fun other => other.target == k && other.entry.getD p.id == leg.entry.getD p.id && other != leg) then
      throw (.conflictingEntry (leg.entry.getD p.id))
    let _ ← d.range leg.extent

private def insertEnd [DecidableEq Key] [DecidableEq Party] (c : Delay.Case Key Party)
    (id : Key) (when : Moment) (part : Portion) (reason : Delay.EndReason) (yes : Option Bool) (asOf : Moment) :
    Except (Issue Key) (Delay.Case Key Party) := do
  let e := Delay.EndOfPerformance.mk c.schedule.ref id when part reason (finding yes asOf)
  if let some old := c.ends.find? (fun x => x.ref == e.ref && x.id == id) then
    if old.when != when || old.part != part || old.reason != reason then throw (.conflictingEntry id)
    if let some previous := old.established.atTime asOf then
      if yes.any (· != previous) then throw (.conflictingEntry id)
      return c
    if yes.isNone then return c
    return {c with ends := e :: c.ends.filter (fun x => x.ref != e.ref || x.id != id)}
  if yes == some false then return c
  if when.before c.schedule.opens then throw .chronology
  return {c with ends := e :: c.ends}

/-- Результат содержит тот же график, прежнюю историю платежей и интервалы
просрочки. Новые записи указывают только на затронутую обязанность. -/
def Book.history [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party)
    (cut asOf : Moment) : Except (Issue Key) (Delay.Case Key Party) := do
  let d ← b.findDuty k
  let mut c := d.case
  if asOf.before cut then throw .chronology
  if c.schedule.completeThrough.before cut then throw .incomplete
  let rows := b.records.filter (fun x => x.target == k && !cut.before x.when)
  for x in rows.eraseDups do
    if rows.any (fun y => y.id == x.id && x != y) then throw (.conflictingEntry x.id)
    let part ← d.range x.extent
    let applies := x.ground.applies k asOf
    let isPerf := x.ground matches .performance ..
    let reason := if isPerf then Delay.EndReason.performance else .otherDischarge
    -- Банковская запись должна иметь один источник. При использовании платежа
    -- из графика расписка о нём служит подтверждением уже проведённой суммы.
    if isPerf && c.schedule.paid.any (fun row => row.when == x.when && row.amount > 0) then throw (.conflictingEntry x.id)
    c ← insertEnd c x.id x.when part reason (Delay.together [applies,x.happened.atTime asOf]) asOf
    if !isPerf then continue
    let proofs := b.proofs.filter (fun p => p.target == k && !asOf.before p.issued)
    for p in proofs.eraseDups do
      if p.operation != x.id then continue
      if proofs.any (fun q => q.id == p.id && q != p) then throw (.conflictingEntry p.id)
      if p.performance != x.when || p.issued.before p.performance then throw .chronology
      if p.part.lo < part.lo || part.hi < p.part.hi || p.part.hi < p.part.lo then throw .scope
      let known := p.authenticAndRelevant.atTime asOf
      -- Непроверенный документ не опровергает самостоятельное доказательство.
      if known != some true then continue
      let acknowledges := p.kind == .receipt || p.kind == .endorsedOriginal
      if x.happened.atTime asOf == some false then throw (.conflictingEntry p.id)
      if acknowledges then
        if let .performance _ accepted := x.ground then
          if accepted.atTime asOf == some false then throw (.conflictingEntry p.id)
      c ← insertEnd c p.id x.when p.part reason (if acknowledges then some true else applies) asOf
  let pacts := b.pacts.filter (fun p => !cut.before p.effective)
  for p in pacts.eraseDups do
    let legs := p.legs.eraseDups.filter (·.target == k)
    if legs.isEmpty then continue
    if pacts.any (fun q => q.id == p.id && p != q) then throw (.conflictingEntry p.id)
    let binding := p.binding asOf
    if binding == some false then continue
    p.validate b
    for leg in legs do
      c ← insertEnd c (leg.entry.getD p.id) p.effective (← d.range leg.extent) .otherDischarge binding asOf
  return {c with schedule := {c.schedule with completeThrough := cut}}

def Book.remaining [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party)
    (cut asOf : Moment) (extent := Extent.whole) := do
  let d ← b.findDuty k
  let c ← b.history k cut asOf
  let p ← c.position (← d.range extent) cut asOf
  return p.outstanding

/-- Сколько единиц в указанной части обязательства действительно исполнено
по каждому моменту. Уже прекращённые единицы не включаются. При совпадении
отметок времени проверяем, зависит ли вклад платежа от порядка оснований. -/
def Book.performanceCredits [DecidableEq Key] [DecidableEq Party] (b : Book Key Party)
    (k : Target Key Party) (extent : Extent) (cut asOf : Moment) : Except (Issue Key) (List Delay.Entry) := do
  let d ← b.findDuty k
  let p ← d.range extent
  let h ← b.history k cut asOf
  let s := h.schedule
  let ends := h.ends.filter (·.ref == s.ref)
  let events := ends.filter (·.reason == Delay.EndReason.performance)
  let times := (s.paid.map (·.when) ++ events.map (·.when)).eraseDups
  let mut out := []
  for time in times do
    if cut.before time then continue
    if time.before s.opens then throw .chronology
    let before ← if time == s.opens then pure (p.hi-p.lo) else
      (h.position p time asOf .beforeEvent).map (·.outstanding)
    let after := (← h.position p time asOf).outstanding
    let mut credit := before-after
    if ends.any (fun e => e.when == time && e.reason != Delay.EndReason.performance) ||
        h.interruptions.any (fun w => w.starts == time || w.resumes == some time) then
      let priorWindows := (h.interruptions.filter (·.starts != time)).map (fun w =>
        if w.resumes == some time then {w with resumes := none} else w)
      let cashOnly := {h with interruptions := priorWindows, ends := h.ends.filter (fun e =>
        e.when != time || e.reason == Delay.EndReason.performance)}
      let othersOnly := {h with
        schedule := {s with paid := s.paid.filter (·.when != time)},
        ends := h.ends.filter (fun e => e.when != time || e.reason != Delay.EndReason.performance)}
      credit := before - (← cashOnly.position p time asOf).outstanding
      if credit != (← othersOnly.position p time asOf).outstanding - after then throw .chronology
    if credit > 0 then out := ⟨time,credit⟩ :: out
  return out

/-- Отдельная обязанность, которую стороны прямо предусмотрели как последствие
соглашения. Её предмет, адресаты и момент возникновения заданы условиями. -/
structure Consequence (Key Party Act : Type) where
  pact : Key
  arises : Moment
  permissible : Evidence
  conditionMet : Evidence
  duty : Obligation Party Act

def Book.consequence [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (e : Consequence Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option (Obligation Party Act)) := do
  if asOf.before cut then throw .chronology
  if cut.before e.arises then return none
  let [p] := (b.pacts.filter (·.id == e.pact)).eraseDups | throw .scope
  if cut.before p.effective then return none
  if e.arises.before p.effective then throw .chronology
  if !((e.duty.debtor == p.left && e.duty.creditor == p.right) ||
      (e.duty.debtor == p.right && e.duty.creditor == p.left)) then throw .scope
  let result := Delay.together [p.binding asOf,e.permissible.atTime asOf,e.conditionMet.atTime asOf]
  if result == some false then return none
  p.validate b
  let some _ := result | throw (.factNeeded p.id)
  return some e.duty

end Obligations.Discharge
