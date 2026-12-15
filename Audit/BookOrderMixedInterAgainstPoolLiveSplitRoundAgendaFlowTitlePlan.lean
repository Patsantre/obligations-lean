import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitlePrefix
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
inductive Instruction (P : Type) where
  | assign (d : Deed P)
  | next
  | route (id : String) (p : P)

def forward : Flow.Event P → Entry P
  | .ordinary x => .ordinary x
  | .send x => .pay x x.recipient

def weave : List (Instruction P) → List (Flow.Event P) → Option (List (Entry P))
  | [],xs => some (xs.map forward)
  | .assign d :: ds,xs => (weave ds xs).map (.cede d :: ·)
  | .next :: ds,x :: xs => (weave ds xs).map (forward x :: ·)
  | .route id p :: ds,.send x :: xs =>
    if id = x.id then (weave ds xs).map (.pay x p :: ·) else none
  | _,_ => none

theorem plain (xs : List (Flow.Event P)) : erase (xs.map forward) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [forward,erase,ih]

theorem woven (ds : List (Instruction P)) (xs : List (Flow.Event P)) (ys : List (Entry P))
    (h : weave ds xs = some ys) : erase ys = xs := by
  induction ds generalizing xs ys with
  | nil => cases Option.some.inj h; exact plain xs
  | cons d ds ih =>
    cases d with
    | assign d =>
      cases t : weave ds xs <;> simp [weave,t] at h
      subst ys
      rw [erase]; exact ih _ _ t
    | next =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        cases t : weave ds xs <;> simp [weave,t] at h
        subst ys
        cases x <;> simp [forward,erase,ih _ _ t]
    | route id p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        cases x with
        | ordinary => contradiction
        | send x =>
          rw [weave] at h
          split at h
          · cases t : weave ds xs <;> simp [t] at h
            subst ys
            simp [erase,ih _ _ t]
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
