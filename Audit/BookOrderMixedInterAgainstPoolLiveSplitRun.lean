import Audit.BookOrderMixedInterAgainstPoolLiveSplitDeal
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
inductive Entry (P : Type) where
  | sell (x : Sale P)
  | pay (id : String) (t : Moment) (x : ClaimTransfer.Payment P Setoff.Subject)

def key : Entry P → String
  | .sell x => x.proposal.id
  | .pay id _ _ => id

def date : Entry P → Moment
  | .sell x => x.proposal.move.effective
  | .pay _ t _ => t

def readEvent (f : Price P) (w : Sheet P) : Entry P → Option (Change P)
  | .sell x => trade f w x
  | .pay id t r => payment f w t id r

theorem exactEvent (f : Price P) (w : Sheet P) (x : Entry P) (c : Change P)
    (h : readEvent f w x = some c) : precise w c := by
  cases x with
  | sell x => exact trade_precise f w x c h
  | pay id t r =>
    simp [readEvent,payment] at h
    obtain ⟨⟨_,_,_,a,b⟩,rfl⟩ := h
    simp [precise]; omega

structure Record (P : Type) where
  sheet : Sheet P
  through : Moment
  seen : List String
  log : List (Entry P × Change P) := []

variable (f : Price P)
def admissible (r : Record P) (x : Entry P) :=
  r.through.before (date x) = true ∧ key x ∉ r.seen

def next (r : Record P) (x : Entry P) (c : Change P) : Record P :=
  ⟨effect r.sheet c,date x,key x :: r.seen,(x,c) :: r.log⟩

def run : Record P → List (Entry P) → Option (Record P)
  | r,[] => some r
  | r,x :: xs => do
    if !r.through.before (date x) || decide (key x ∈ r.seen) then none else
    let c ← readEvent f r.sheet x
    run (next r x c) xs

inductive Trace : Record P → List (Entry P) → Record P → Prop
  | nil (r) : Trace r [] r
  | step {r x c xs z} (ok : admissible r x) (exec : readEvent f r.sheet x = some c)
      (rest : Trace (next r x c) xs z) : Trace r (x :: xs) z

theorem exactRun (r : Record P) (xs : List (Entry P)) (z : Record P) :
    run f r xs = some z ↔ Trace f r xs z := by
  induction xs generalizing r with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil _
    intro h; cases h; rfl
  | cons x xs ih =>
    have guard : (!r.through.before (date x) || decide (key x ∈ r.seen)) = false ↔ admissible r x := by
      simp [admissible]
    constructor
    · intro h
      cases k : (!r.through.before (date x) || decide (key x ∈ r.seen)) with
      | true => simp only [run,k,if_true] at h
      | false =>
        cases e : readEvent f r.sheet x with
        | none => simp [run,k,e] at h
        | some c =>
          simp only [run,k,Bool.false_eq_true,if_false,e] at h
          exact .step (guard.mp k) e ((ih _).mp h)
    intro h
    cases h with
    | step ok e rest =>
      simp only [run,guard.mpr ok,Bool.false_eq_true,if_false,e]
      exact (ih _).mpr rest

theorem conserved {r z : Record P} {xs : List (Entry P)} {n : Nat}
    (h : Trace f r xs z) (v : sound n r.sheet) : sound n z.sheet := by
  induction h with
  | nil => exact v
  | step _ _ _ ih => exact ih (preserves _ _ _ _ v)
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
