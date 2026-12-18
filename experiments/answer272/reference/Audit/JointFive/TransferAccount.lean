import Audit.JointFive.TimelineLaws
namespace Obligations.Audit.JointFive.Replay
open Trial272

/-- Параметры одной истории попадут и в допуск, и в расчёт.
Изначальная дата заявления в данном семействе всегда 20.
Время осведомлённости о письме можно задать отдельно. -/
def file (ev : Input) (d : Timeline.Dates) (deal : Timeline.Deal := {}) : Timeline.File :=
  {dates := {d with assessment := ev.cut,known := ev.knownThrough}
   deal,reading := Transfer.readAs ev.reading}

def assessedBill (f : Timeline.File) : Outcomes :=
  match Timeline.throughFilter f with
  | some (.ok z) =>
    match z.readStatement with
    | .ok xs => one xs
    | .error _ => []
  | _ => []

theorem statement_iff (f : Timeline.File) (x : Record) :
    assessedBill f = one x ↔
      ∃ z, Timeline.direct f = .ok z ∧ z.readStatement = .ok x := by
  have link : ∀ z, Timeline.direct f = .ok z ↔ Timeline.throughFilter f = some (.ok z) :=
    fun z => (Timeline.via_filter f z).symm
  simp only [link]
  unfold assessedBill
  cases h : Timeline.throughFilter f with
  | none => simp [one]
  | some r =>
    cases r with
    | error _ => simp [one]
    | ok z =>
      simp only [Option.some.injEq,Except.ok.injEq,exists_eq_left]
      cases hr : z.readStatement <;> simp [one,hr]

def senderBill (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [who,ground,msg] =>
    assessedBill (file ev (Timeline.days ground ground 0)
      {sender := Transfer.writer who,receipt := some (on msg)})
  | _ => []

def requirementsBill (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [law,special,limit,approval] =>
    assessedBill (file ev (Timeline.days 9 9 0)
      {lawBan := on law,specialConsent := on special,covenant := on limit,consent := on approval})
  | _ => []

def sizeBill (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [cap,part,pre] =>
    assessedBill (file ev (Timeline.days 9 9 0) {cap,share := part,paid := pre})
  | _ => []

def chronologyBill (ev : Input) : Outcomes :=
  match ev.history.2 with
  | [basis,opens,mat] => assessedBill (file ev (Timeline.days basis opens mat))
  | _ => []

def dayBill (ev : Input) (meaning : Timeline.Meaning := .actualMaturity) : Option Timeline.File :=
  match ev.history.2 with
  | [author,basis,opens,due] =>
    some {file ev (Timeline.within basis opens due)
      {sender := Transfer.writer author,learned := some (Timeline.day 10)} with meaning}
  | _ => none

def withinBill (ev : Input) :=
  (dayBill ev).elim [] assessedBill

end Obligations.Audit.JointFive.Replay
