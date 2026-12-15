import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowRun
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
abbrev Item (P : Type) := Nat × Flow.Event P
structure File (P : Type) where
  docket : Docket P
  target : Target P
  evidence : Evidence
  actions : List (Item P)
  mail : List (Mail P) := []

def tag (e : Item P) : Tag :=
  match e.2 with
  | .ordinary x => Agenda.tag (e.1,x)
  | .send x => extra x.time 37 e.1

def keys (f : File P) := f.actions.map tag ++ f.mail.bind dates

def valid (f : File P) :=
  Titles.Former.fresh Prod.fst f.actions && Titles.Former.fresh Prod.fst f.mail &&
  (keys f).all (fun k => f.docket.through.day < k.1.day) &&
  f.mail.all (fun m => f.docket.through.day < m.2.sent.day) &&
  f.actions.all (fun e => match e.2 with
    | .ordinary (.offset q) => q.notice.delivered.isSome
    | _ => true)

variable (f : File P) (c : Clock)
def letter (m : Mail P) : Letter P :=
  {m.2 with
    sent := pad (keys f) m.2.sent
    confirmed := m.2.confirmed.map (c ∘ proof m.1)
    mayPayOldAgain := m.2.mayPayOldAgain.map (c ∘ again m.1)
    delivery := match m.2.delivery with
    | .received t => .received (c (arrival m.1 t))
    | .deemed t => .deemed (c (arrival m.1 t))
    | d => d}

def action (e : Item P) : Flow.Event P :=
  let t := c (tag e)
  match e.2 with
  | .ordinary (.transfer x) => .ordinary (.transfer {x with
      proposal := {x.proposal with
        move.effective := t
        consent := x.proposal.consent.map fun k => {k with effective := pad (keys f) k.effective}}})
  | .ordinary (.wire x) => .ordinary (.wire {x with time := t})
  | .ordinary (.offset q) => .ordinary (.offset {q with notice.orderInDay := t.withinDay})
  | .send x => .send {x with time := t}

def moment : Flow.Event P → Option Moment
  | .ordinary x => Agenda.moment x
  | .send x => some x.time

theorem exactTime (r : Relation) (x : Item P) (v : valid f = true) (m : x ∈ f.actions) :
    moment (action f (stamp (keys f) r) x) = some (stamp (keys f) r (tag x)) := by
  obtain ⟨i,x⟩ := x
  cases x with
  | send => rfl
  | ordinary x =>
  cases x with
  | transfer | wire => rfl
  | offset q =>
    have ok := (List.all_eq_true.mp ((Bool.and_eq_true ..).mp v).2 _ m)
    have day := sameDay (keys f) r (tag (i,Event.ordinary (.offset q)))
    cases h : q.notice.delivery.day with
    | none => simp [Setoff.Notice.delivered,h] at ok
    | some d =>
      simp [tag,Agenda.tag,Setoff.Notice.delivered,h] at day
      simp [moment,Agenda.moment,action,Agenda.tag,Setoff.Notice.delivered,h,tag]
      exact congrArg (fun k => Moment.mk k _) day.symm

end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
