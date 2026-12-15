import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowPost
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
inductive Event (P : Type) where
  | ordinary (x : Round.Event P)
  | send (x : Funds.Transfer P)

variable (b : Base P) (v : Evidence) (letters : List (Letter P))
def step (w : State P) : Event P → Option (State P)
  | .ordinary x => (Round.step b letters w.book x).bind (append b v w x)
  | .send x => (remit (ledger w) x).map (update w x)

def run : State P → List (Event P) → Option (State P)
  | w,[] => some w
  | w,x :: xs => (step b v letters w x).bind fun y => run y xs

inductive Trace : State P → List (Event P) → State P → Prop
  | nil (w) : Trace w [] w
  | ordinary {w y z x j xs} (original : Round.step b letters w.book x = some j)
      (added : append b v w x j = some y) (rest : Trace y xs z) :
      Trace w (.ordinary x :: xs) z
  | send {w z x l xs} (payment : remit (ledger w) x = some l)
      (rest : Trace (update w x l) xs z) : Trace w (.send x :: xs) z

theorem exactRun (w : State P) (xs : List (Event P)) (z : State P) :
    run b v letters w xs = some z ↔ Trace b v letters w xs z := by
  constructor
  · intro h
    induction xs generalizing w with
    | nil => cases Option.some.inj h; exact .nil _
    | cons x xs ih =>
      cases x with
      | ordinary x =>
        cases g : Round.step b letters w.book x with
        | none => simp [run,step,g] at h
        | some j =>
          cases e : append b v w x j with
          | none => simp [run,step,g,e] at h
          | some y =>
            simp [run,step,g,e] at h
            exact .ordinary g e (ih y h)
      | send x =>
        cases g : remit (ledger w) x with
        | none => simp [run,step,g] at h
        | some l =>
          simp [run,step,g] at h
          exact .send g (ih _ h)
  intro h
  induction h with
  | nil => rfl
  | ordinary g e _ ih => simp [run,step,g,e,ih]
  | send g _ ih => simp [run,step,g,ih]

theorem invariant {w z : State P} {xs : List (Event P)} {rows : Rows P}
    (h : Trace b v letters w xs z) (s : safe b v rows w) :
    safe b v rows z ∧ principal z = principal w := by
  induction h with
  | nil => exact ⟨s,rfl⟩
  | ordinary g e _ ih =>
    obtain ⟨q,t⟩ := extend b v letters _ _ _ _ s g e
    obtain ⟨u,i⟩ := ih q
    exact ⟨u,i.trans t⟩
  | send g _ ih =>
    obtain ⟨q,t⟩ := remit_safe _ _ _ s g
    obtain ⟨u,i⟩ := ih q
    exact ⟨u,i.trans t⟩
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
