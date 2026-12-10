import Obligations.SuretyExtinction

/-! Сарбаш, гл. 3, § 17, с. 182–183. Проверка установленных фактов
отправки, передачи и прямо оговорённого начала действия гарантии. -/
namespace Obligations.IndependentGuarantee
open Surety (Moment)

inductive Start (Key : Type) where
  | dispatch | dated (day : Nat) | event (key : Key)
  | receipt | writtenAcceptance | beneficiaryPerformance (key : Key)

namespace Commencement
variable {Key Party : Type}

inductive Issue where
  | incomplete | orderUnknown | conflictingDispatch | predatesDocument | deadlineUnsettled | releaseDateUnproved
  deriving DecidableEq

/-- Момент известен с точностью до дня либо до порядка событий в этот день. -/
structure Stamp where
  day : Nat
  ordinal : Option Nat
  deriving DecidableEq

def Stamp.exact (t : Moment) : Stamp := ⟨t.day,some t.withinDay⟩

inductive Release where
  | recorded (time : Stamp)
  | byReceipt (latest : Stamp)
  deriving DecidableEq

def Release.bound : Release → Stamp
  | .recorded t | .byReceipt t => t

inductive When where
  | endOfDay (d : Nat)
  | atMoment (t : Moment)
  | undatedOrder (d : Nat)
  deriving DecidableEq

def When.day : When → Nat
  | .endOfDay d | .undatedOrder d => d
  | .atMoment t => t.day

def When.forEvent (day : Nat) : Option Nat → When
  | none => .undatedOrder day
  | some n => .atMoment ⟨day,n⟩

/-- Для прежнего подневного журнала обе отметки без времени обозначают
подневное сравнение. Если известное время существенно для результата,
требуется уточнить порядок второго события. -/
def Stamp.reached (s : Stamp) (q : When) : Except Issue Bool :=
  if s.day != q.day then .ok (s.day < q.day)
  else match q, s.ordinal with
    | .endOfDay _,_ | .undatedOrder _,none | .undatedOrder _,some 0 => .ok true
    | .atMoment t,some n => .ok (n ≤ t.withinDay)
    | _,_ => .error .orderUnknown

def When.covers (horizon query : When) : Bool :=
  if horizon.day != query.day then query.day < horizon.day
  else match horizon,query with
    | .endOfDay _,_ => true
    | .atMoment h,.atMoment q => q.withinDay ≤ h.withinDay
    | _,_ => false

inductive Action (Key : Type) where
  | prepared | dispatched | handedOver | received | acceptanceDelivered (written : Bool) | performed (key : Key)
  deriving DecidableEq

structure Entry (Key Party : Type) where
  document : Key
  sender : Party
  recipient : Party
  atTime : Moment
  action : Action Key
  /-- Подлинность, окончательная редакция и квалификация действия
  установлены. Для акцепта также проверена требуемая письменная форма. -/
  verified : Bool := true

inductive Due where
  | contractual (atTime : Moment)
  | reasonableThrough (lastDay : Nat)
  | timelyActionEstablished
  | unsettled

def Due.deemed : Due → Except Issue Moment
  | .contractual t => .ok t
  | .reasonableThrough day => .ok ⟨day+1,0⟩
  | .timelyActionEstablished | .unsettled => .error .deadlineUnsettled

structure History (Key Party : Type) where
  entries : List (Entry Key Party) := []
  /-- До этой границы проверены все относящиеся к делу записи. -/
  completeThrough : Option When := none
  designated : List Party := []
  performanceDue : Key → Due := fun _ => .unsettled

structure Parties (Party : Type) where
  issuer : Party
  beneficiary : Party
  principal : Party

private def firstMoment (a : Option Moment) (b : Moment) : Option Moment :=
  match a with
  | none => some b
  | some t => some (if b.before t then b else t)

def History.first [DecidableEq Key] (h : History Key Party) (id : Key) (q : When)
    (qualifies : Entry Key Party → Bool) : Except Issue (Option Moment) := do
  let found := h.entries.foldl (fun prior e =>
    if e.verified && e.document = id && e.atTime.day ≤ q.day && qualifies e
    then firstMoment prior e.atTime else prior) none
  -- Для доказанного первого события достаточно полноты на момент события.
  -- Для отрицательного вывода нужна полнота до проверяемой границы.
  if let some t := found then
    let need := if (When.atMoment t).covers q then q else .atMoment t
    if !h.completeThrough.any (·.covers need) then throw .incomplete
    if ← (Stamp.exact t).reached q then return some t
  if !h.completeThrough.any (·.covers q) then throw .incomplete
  return none

def History.release [DecidableEq Key] [DecidableEq Party] (h : History Key Party)
    (id : Key) (p : Parties Party) (q : When) : Except Issue (Option Moment) :=
  h.first id q fun e => e.sender = p.issuer && e.recipient != p.issuer &&
    (e.recipient = p.beneficiary || e.recipient = p.principal || h.designated.contains e.recipient) &&
    (e.action = .dispatched || e.action = .handedOver)

theorem otherEntryLeavesDispatch [DecidableEq Key] [DecidableEq Party] (h : History Key Party)
    (id : Key) (p : Parties Party) (q : When) (e : Entry Key Party)
    (notSent : e.action ≠ .dispatched) (notHanded : e.action ≠ .handedOver) :
    ({h with entries := e :: h.entries}).release id p q = h.release id p q := by
  simp [History.release,History.first,List.foldl,notSent,notHanded]

def History.receivedBy [DecidableEq Key] [DecidableEq Party] (h : History Key Party)
    (p : Parties Party) (e : Entry Key Party) : Bool :=
  e.recipient = p.beneficiary &&
    ((e.action = .handedOver && e.sender = p.issuer) ||
     (e.action = .received && (e.sender = p.issuer || e.sender = p.principal || h.designated.contains e.sender)))

def History.additional [DecidableEq Key] [DecidableEq Party] (h : History Key Party)
    (id : Key) (p : Parties Party) (sent : Stamp) (q : When) (rule : Start Key) :
    Except Issue (Option Stamp) := do
  match rule with
  | .receipt =>
    let arrival ← h.first id q (h.receivedBy p)
    if arrival.any (fun r => r.day < sent.day || (r.day = sent.day && sent.ordinal.any (r.withinDay < ·))) then
      throw .conflictingDispatch
    return arrival.map Stamp.exact
  | .writtenAcceptance =>
    let reply ← h.first id q fun e => e.action = .acceptanceDelivered true && e.sender = p.beneficiary &&
      e.recipient = p.issuer && (e.atTime.day > sent.day ||
        (e.atTime.day = sent.day && sent.ordinal.all (· ≤ e.atTime.withinDay)))
    if reply.any (fun r => r.day = sent.day && sent.ordinal.isNone) then throw .orderUnknown
    return reply.map Stamp.exact
  | .beneficiaryPerformance key =>
    let qualifies := fun (e : Entry Key Party) =>
      e.action = .performed key && e.sender = p.beneficiary && e.recipient = p.principal
    let due := h.performanceDue key
    if let .timelyActionEstablished := due then
      return (← h.first id q qualifies).map Stamp.exact
    let limit ← due.deemed
    let untilDue := if (When.atMoment limit).covers q then q else .atMoment limit
    let action ← h.first id untilDue qualifies
    if let some actual := action then return some (Stamp.exact actual)
    if ← (Stamp.exact limit).reached q then return some (Stamp.exact limit)
    return none
  | _ => return none

end Commencement
end Obligations.IndependentGuarantee
