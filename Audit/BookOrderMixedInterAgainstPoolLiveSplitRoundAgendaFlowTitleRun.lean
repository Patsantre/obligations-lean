import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleAccrue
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
namespace Title
structure Register (P : Type) where
  core : Flow.State P
  rights : Rights P
  deeds : List (Deed P) := []
  actual : List (Funds.Transfer P) := []

def init (w : Flow.State P) : Register P := ⟨w,start w,[],[]⟩

inductive Entry (P : Type) where
  | cede (d : Deed P)
  | ordinary (x : Round.Event P)
  | pay (x : Funds.Transfer P) (toParty : P)

def erase : List (Entry P) → List (Flow.Event P)
  | [] => []
  | .cede _ :: xs => erase xs
  | .ordinary x :: xs => .ordinary x :: erase xs
  | .pay x _ :: xs => .send x :: erase xs

def allowed (w : Register P) (d : Deed P) :=
  refundable d.key && d.id != "" && !(w.deeds.map Deed.id).contains d.id &&
  d.seller != d.buyer && d.buyer != d.key.2.2.1 &&
  0 < d.units && d.units ≤ balance d.seller (w.rights d.key)

def authorized (w : Register P) (x : Funds.Transfer P) (p : P) :=
  (decide (p = x.recipient) || refundable (paymentKey x)) &&
    x.units ≤ balance p (w.rights (paymentKey x))

variable (b : Base P) (v : Evidence) (letters : List (Letter P))

def step (w : Register P) : Entry P → Option (Register P)
  | .cede d => if allowed w d then
      some {w with rights := moveRight w.rights d, deeds := d :: w.deeds} else none
  | .ordinary x => (Flow.step b v letters w.core (.ordinary x)).map fun z =>
      {w with core := z,rights := accrue w.core z w.rights}
  | .pay x p => if authorized w x p then
      (Flow.step b v letters w.core (.send x)).map fun z =>
        {w with core := z,rights := debit w.rights (paymentKey x) p x.units, actual := {x with recipient := p} :: w.actual}
    else none

def run : Register P → List (Entry P) → Option (Register P)
  | w,[] => some w
  | w,x :: xs => (step b v letters w x).bind fun z => run z xs

theorem projection (w z : Register P) (xs : List (Entry P))
    (h : run b v letters w xs = some z) :
    Flow.run b v letters w.core (erase xs) = some z.core := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; rfl
  | cons x xs ih =>
    cases t : step b v letters w x with
    | none => simp [run,t] at h
    | some y =>
      simp only [run,t,Option.bind] at h
      have g := ih y h
      cases x with
      | cede d =>
        simp only [step] at t
        split at t
        · cases Option.some.inj t; exact g
        contradiction
      | ordinary x =>
        cases e : Flow.step b v letters w.core (.ordinary x) <;> simp [step,e] at t
        subst y
        simpa [erase,Flow.run,e] using g
      | pay x p =>
        simp only [step] at t
        split at t
        · cases e : Flow.step b v letters w.core (.send x) <;> simp [e] at t
          subst y
          simpa [erase,Flow.run,e] using g
        contradiction
end Title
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
