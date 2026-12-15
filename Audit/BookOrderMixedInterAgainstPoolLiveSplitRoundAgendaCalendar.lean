import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundFinal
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
abbrev Tag := Timeline.Event
abbrev Item (P : Type) := Nat × Round.Event P
abbrev Mail (P : Type) := Nat × Letter P

structure File (P : Type) where
  docket : Docket P
  target : Target P
  actions : List (Item P)
  mail : List (Mail P) := []

def tag (e : Item P) : Tag :=
  match e.2 with
  | .transfer x => extra x.proposal.move.effective 31 e.1
  | .wire x => extra x.time 32 e.1
  | .offset q => extra (q.notice.delivered.getD ⟨0,0⟩) 33 e.1

def arrival (id : Nat) (t : Moment) := extra t 34 id
def proof (id : Nat) (t : Moment) := extra t 35 id
def again (id : Nat) (t : Moment) := extra t 36 id

def dates (m : Mail P) : List Tag :=
  let sent := match m.2.delivery with
    | .received t | .deemed t => [arrival m.1 t]
    | _ => []
  sent ++ (m.2.confirmed.map (proof m.1)).toList ++ (m.2.mayPayOldAgain.map (again m.1)).toList

def keys (f : File P) := f.actions.map tag ++ f.mail.bind dates

def valid (f : File P) :=
  Titles.Former.fresh Prod.fst f.actions && Titles.Former.fresh Prod.fst f.mail &&
  (keys f).all (fun k => f.docket.through.day < k.1.day) &&
  f.mail.all (fun m => f.docket.through.day < m.2.sent.day) &&
  f.actions.all (fun e => match e.2 with
    | .offset q => q.notice.delivered.isSome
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

def action (e : Item P) : Round.Event P :=
  let t := c (tag e)
  match e.2 with
  | .transfer x => .transfer {x with
      proposal := {x.proposal with
        move.effective := t
        consent := x.proposal.consent.map fun k => {k with effective := pad (keys f) k.effective}}}
  | .wire x => .wire {x with time := t}
  | .offset q => .offset {q with notice.orderInDay := t.withinDay}

def moment : Round.Event P → Option Moment
  | .transfer x => some x.proposal.move.effective
  | .wire x => some x.time
  | .offset q => q.notice.delivered

theorem exactTime (r : Relation) (x : Item P) (v : valid f = true) (m : x ∈ f.actions) :
    moment (action f (stamp (keys f) r) x) = some (stamp (keys f) r (tag x)) := by
  obtain ⟨i,x⟩ := x
  cases x with
  | transfer | wire => rfl
  | offset q =>
    have ok := (List.all_eq_true.mp ((Bool.and_eq_true ..).mp v).2 _ m)
    have day := sameDay (keys f) r (tag (i,Round.Event.offset q))
    cases h : q.notice.delivery.day with
    | none => simp [Setoff.Notice.delivered,h] at ok
    | some d =>
      simp [tag,Setoff.Notice.delivered,h] at day
      simp [moment,action,Setoff.Notice.delivered,h,tag]
      exact congrArg (fun k => Moment.mk k _) day.symm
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
