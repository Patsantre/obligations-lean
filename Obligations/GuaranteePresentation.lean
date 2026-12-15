import Obligations.GuaranteeCommencement

/-! Сарбаш, гл. 3, § 18, с. 183–184. Предъявление одной редакции
требования. Время сдачи полного комплекта и время его доставки вычисляются
по документам, которые действительно нужны по условиям гарантии. -/
namespace Obligations.IndependentGuarantee

inductive Subject (Key : Type) where
  | money (currency : Key) | shares (issueId : Key) | bonds (issueId : Key) | genericGoods (description : Key)
  deriving DecidableEq

structure Demand (Key Party : Type) where
  id : Key
  guarantee : Key
  fromParty : Party
  toParty : Party
  subject : Subject Key
  statedEvent : Key
  requested : Nat
  presentedOn : Nat
  deriving DecidableEq

namespace Presentation
open Surety (Moment)
variable {Key Party : Type}

inductive Channel (Key : Type) where | post | hand | electronic (address : Key) | courier (service : Key)
  deriving DecidableEq
inductive CopyForm where | original | copy | certifiedCopy deriving DecidableEq
structure Requirement (Key : Type) where
  kind : Key
  /-- Пустое ограничение означает, что форма экземпляра особо не оговорена. -/
  forms : Option (List CopyForm) := none
  deriving DecidableEq
inductive DeadlineRule where | dispatch | receipt deriving DecidableEq
inductive Supplements where | together | linked | unresolved deriving DecidableEq
structure Policy (Key : Type) where
  deadline : DeadlineRule := .dispatch
  required : List (Requirement Key) := []
  channels : Option (List (Channel Key)) := none
  supplements : Supplements := .unresolved
  /-- Установленная текстом гарантии граница внутри последнего дня. -/
  lastOrdinal : Option Nat := none
  deriving DecidableEq

inductive Form where | oral | signedPaper | authenticatedElectronic | unidentifiedWriting deriving DecidableEq
inductive Delivery where
  | received (time : Moment) | deemed (time : Moment)
  | notDelivered | unproved
  deriving DecidableEq
inductive Arrival where | atTime (time : Moment) | waiting | unknown deriving DecidableEq

private def earlier (a b : Moment) := if a.before b then a else b
private def later (a b : Moment) := if a.before b then b else a

structure Times where
  sent : Moment
  arrived : Arrival
  deriving DecidableEq

/-- Для двух обязательных частей берём момент, когда имелись обе. -/
def Times.both (a b : Times) : Times := ⟨later a.sent b.sent, match a.arrived,b.arrived with
  | .waiting,_ | _,.waiting => .waiting
  | .atTime x,.atTime y => .atTime (later x y)
  | _,_ => .unknown⟩

/-- Три независимых минимума по повторным копиям одного документа. -/
private structure Copies where
  sent : Option Moment := none
  received : Option Moment := none
  unprovedFrom : Option Moment := none

private def Copies.add (copies : Copies) (copy : Times) : Copies :=
  let update := fun (old : Option Moment) (stamp : Moment) => some (old.elim stamp (earlier stamp))
  let next := {copies with sent := update copies.sent copy.sent}
  match copy.arrived with
  | .atTime got => {next with received := update copies.received got}
  | .unknown => {next with unprovedFrom := update copies.unprovedFrom copy.sent}
  | .waiting => next

private def Copies.first (copies : Copies) : Option Times := copies.sent.map fun sent =>
  let arrival := match copies.received with
    | some got => if copies.unprovedFrom.any (·.before got) then .unknown else .atTime got
    | none => if copies.unprovedFrom.isSome then .unknown else .waiting
  ⟨sent, arrival⟩

def Times.filed (times : Times) : DeadlineRule → Arrival
  | .dispatch => .atTime times.sent
  | .receipt => times.arrived

theorem postingDateIndependentOfDelivery (sent : Moment) (one two : Arrival) :
    (Times.mk sent one).filed .dispatch = (Times.mk sent two).filed .dispatch := rfl

def Policy.withinDeadline (p : Policy Key) (last : Nat) (t : Moment) : Bool :=
  t.day < last || (t.day = last && p.lastOrdinal.all (fun n => t.withinDay ≤ n))

structure Annex (Key : Type) where
  kind : Key
  form : CopyForm
  /-- Внешние признаки позволяют отнести приложение к названному виду.
  Неустановленное соответствие оставляет вопрос открытым. -/
  conforms : Option Bool := some true
  /-- Только указания на обстоятельства, сделанные или принятые самим
  бенефициаром как часть его заявления. -/
  stated : List Key := []

structure Packet (Key Party : Type) where
  guarantee : Key
  demand : Key
  fromParty : Party
  toParty : Party
  channel : Channel Key
  /-- Почта приняла письмо, состоялось вручение или подтверждена надлежащая
  отправка согласованным способом. Заготовка письма этой отметки не даёт. -/
  sent : Moment
  delivery : Delivery
  annexes : List (Annex Key) := []
  inventoryKnown : Bool := true
  /-- Для иного канала отдельно установлено, что именно передача в него
  сохраняет срок, как предусмотрено условиями или применимыми правилами. -/
  dispatchCounts : Bool := false
  /-- Для отдельного отправления установлено, входит ли оно в тот же
  предъявленный к рассмотрению комплект. Основное письмо учитывается всегда. -/
  accompaniesRequest : Option Bool := none

inductive Issue where
  | correctionScope
  | chronology | inventory | delivery | supplementScope | duplicate | recordMismatch | recordMissing | channelEffect
  | holderDuringTransit
  deriving DecidableEq

private def Packet.times (p : Packet Key Party) (rule : DeadlineRule) (asOf : Commencement.When) : Except Issue Times := do
  if let .hand := p.channel then
    match p.delivery with
    | .received atTime | .deemed atTime =>
      if atTime = p.sent then return ⟨p.sent,.atTime atTime⟩
    | _ => pure ()
    throw .chronology
  match p.channel with
  | .courier _ | .electronic _ => if rule = .dispatch && !p.dispatchCounts then throw .channelEffect
  | _ => pure ()
  match p.delivery with
  | .notDelivered => return ⟨p.sent,.waiting⟩
  | .unproved => return ⟨p.sent,.unknown⟩
  | .received t | .deemed t =>
    if t.before p.sent then throw .chronology
    return ⟨p.sent,if asOf.covers (.atMoment t) then .atTime t else .waiting⟩

structure Filing (Key Party : Type) where
  main : Packet Key Party
  form : Form
  subject : Subject Key
  requested : Nat
  /-- Заявленный гарантийный случай. Ссылка должна обнаруживаться
  в подписанном требовании или в одном из относящихся к нему приложений. -/
  ground : Key
  bodyStates : List Key := []
  additions : List (Packet Key Party) := []

def Packet.arrival (p : Packet Key Party) (asOf : Commencement.When) : Except Issue Arrival := do
  if !asOf.covers (.atMoment p.sent) then return .waiting
  return (← p.times .receipt asOf).arrived

def Packet.filingTime (p : Packet Key Party) (rule : DeadlineRule) (asOf : Commencement.When) :
    Except Issue Arrival := do
  if !asOf.covers (.atMoment p.sent) then return .waiting
  return (← p.times rule asOf).filed rule

/-- Доставка самого требования может предшествовать доставке полного комплекта. -/
def Filing.requestArrival (f : Filing Key Party) (asOf : Commencement.When) := f.main.arrival asOf

def Filing.related [DecidableEq Key] [DecidableEq Party] (f : Filing Key Party) (p : Packet Key Party) : Bool :=
  p.guarantee = f.main.guarantee && p.demand = f.main.demand &&
    p.fromParty = f.main.fromParty && p.toParty = f.main.toParty

def Filing.demandAt (f : Filing Key Party) (t : Moment) : Demand Key Party :=
  ⟨f.main.demand,f.main.guarantee,f.main.fromParty,f.main.toParty,f.subject,f.ground,f.requested,t.day⟩

inductive Defect (Key : Type) where
  | writing | wrongChannel | ground | differentEvent | differentInstrument | wrongParties | missing (kind : Key)
  deriving DecidableEq
inductive Record (Key : Type) where
  | notSent | defective (why : Defect Key) | assembled (times : Times)
  deriving DecidableEq

inductive Assessment (Key : Type) where
  | notSent | defective (why : Defect Key) | outsidePeriod
  /-- При отправке в срок момент предъявления уже может быть доказан. -/
  | inTransit (timelyFiling : Option Moment)
  | receiptUnproved (timelyFiling : Option Moment)
  | complete (filed delivered : Moment)
  deriving DecidableEq

def Policy.atFiling (p : Policy Key) (last : Nat) (filed : Moment) (delivered : Arrival) : Assessment Key :=
  if !p.withinDeadline last filed then .outsidePeriod else
    match delivered with
    | .atTime arrival => .complete filed arrival
    | .waiting => .inTransit (some filed)
    | .unknown => .receiptUnproved (some filed)

theorem completeRequiresTimelyFiling (p : Policy Key) (last : Nat) (filed got t d : Moment)
    (complete : p.atFiling last filed (.atTime got) = .complete t d) :
    p.withinDeadline last t = true ∧ got = d := by
  cases h : p.withinDeadline last filed <;> simp [Policy.atFiling,h] at complete
  obtain ⟨rfl,rfl⟩ := complete
  exact ⟨h,rfl⟩

private inductive Need (Key : Type) where | ground (event : Key) | document (required : Requirement Key)

private def Packet.containsNeed [DecidableEq Key] (p : Packet Key Party) (need : Need Key) : Option Bool := Id.run do
  let mut unknown := !p.inventoryKnown
  for a in p.annexes do
    match need with
    | .ground event => if a.stated.contains event then return some true
    | .document req =>
      if a.kind = req.kind && req.forms.all (·.contains a.form) then
        if a.conforms = some true then return some true
        if a.conforms.isNone then unknown := true
  return if unknown then none else some false

private def cover [DecidableEq Key] (main : Packet Key Party) (packets : List (Packet Key Party)) (need : Need Key)
    (rule : DeadlineRule) (asOf : Commencement.When) : Except Issue (Option Times) := do
  if main.containsNeed need = some true then return some (← main.times rule asOf)
  let mut copies : Copies := {}
  let mut possible : List (Packet Key Party) := []
  for packet in packets do
    match packet.containsNeed need with
    | some true =>
      copies := copies.add (← packet.times rule asOf)
    | some false => pure ()
    | none => possible := packet :: possible
  let known := copies.first
  for packet in possible do
    if known.isNone then throw .inventory
    if (copies.add (← packet.times rule asOf)).first != known then throw .inventory
  return known

private def Filing.assemble [DecidableEq Key] (f : Filing Key Party) (p : Policy Key)
    (packets : List (Packet Key Party)) (asOf : Commencement.When) : Except Issue (Record Key) := do
  let mut times ← f.main.times p.deadline asOf
  if !f.bodyStates.contains f.ground then
    let some part ← cover f.main packets (.ground f.ground) p.deadline asOf | return .defective .ground
    times := times.both part
  for req in p.required do
    let some part ← cover f.main packets (.document req) p.deadline asOf | return .defective (.missing req.kind)
    times := times.both part
  return .assembled times

/-- Когда связь писем не установлена, выбирается только дефект, который
сохраняется даже с учётом дополнений. Первое замечание по основному
письму может быть уже устранено в приложении. -/
def reconcile [DecidableEq Key] (alone joined : Record Key) : Except Issue (Record Key) :=
  if alone = joined then .ok joined
  else match alone, joined with
    | .defective _, .defective _ => .ok joined
    | _, _ => .error .supplementScope

private def Filing.inspectContents [DecidableEq Key] [DecidableEq Party] (f : Filing Key Party) (p : Policy Key)
    (asOf : Commencement.When) : Except Issue (Record Key) := do
  let allowed := fun (k : Channel Key) => p.channels.all (·.contains k)
  let extra := f.additions.filter fun x => f.related x && allowed x.channel &&
    asOf.covers (.atMoment x.sent)
  if p.supplements = .together || extra.isEmpty then return ← f.assemble p [f.main] asOf
  if p.supplements = .linked then return ← f.assemble p (f.main :: extra) asOf
  let alone ← f.assemble p [f.main] asOf
  let joined ← f.assemble p (f.main :: extra) asOf
  reconcile alone joined

def Filing.inspect [DecidableEq Key] [DecidableEq Party] (f : Filing Key Party) (p : Policy Key)
    (asOf : Commencement.When) : Except Issue (Record Key) := do
  if !asOf.covers (.atMoment f.main.sent) then return .notSent
  if f.form = .oral || f.form = .unidentifiedWriting then return .defective .writing
  let allowed := fun (k : Channel Key) => p.channels.all (·.contains k)
  if !allowed f.main.channel then return .defective .wrongChannel
  f.inspectContents p asOf

/-- Каждый обязательный реквизит проверяется самостоятельно, чтобы в ответе
банка можно было сопоставить все установленные замечания к одному комплекту. -/
def Filing.knownDefects [DecidableEq Key] [DecidableEq Party] (f : Filing Key Party) (p : Policy Key)
    (asOf : Commencement.When) : List (Defect Key) := Id.run do
  if !asOf.covers (.atMoment f.main.sent) then return []
  let mut faults := []
  if f.form = .oral || f.form = .unidentifiedWriting then faults := [.writing]
  if !p.channels.all (·.contains f.main.channel) then faults := faults ++ [.wrongChannel]
  if let .ok (.defective why) := f.inspectContents {p with required := []} asOf then faults := faults ++ [why]
  -- Указание обстоятельства проверено выше. Для каждого документа
  -- используем тот же состав отправлений и ту же оценку его формы.
  let documentsOnly := {f with bodyStates := [f.ground]}
  for req in p.required do
    if let .ok (.defective why) := documentsOnly.inspectContents {p with required := [req]} asOf then
      faults := faults ++ [why]
  return faults.eraseDups

theorem oralDemandFails [DecidableEq Key] [DecidableEq Party] (f : Filing Key Party) (p : Policy Key)
    (asOf : Commencement.When) (presented : asOf.covers (.atMoment f.main.sent) = true) (oral : f.form = .oral) :
    f.inspect p asOf = .ok (.defective .writing) := by simp [Filing.inspect,oral,presented]; rfl

end Presentation
end Obligations.IndependentGuarantee
