import Audit.BookOrderMixedInterAgainstPoolLiveTransition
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
def insert (x : Action P) : List (Action P) → List (Action P)
  | [] => [x]
  | y :: ys => if (time x).before (time y) then x :: y :: ys else y :: insert x ys

def sort : List (Action P) → List (Action P)
  | [] => []
  | x :: xs => insert x (sort xs)

theorem member (x : Action P) (xs : List (Action P)) : x ∈ sort xs ↔ x ∈ xs := by
  have ins (y : Action P) (ys : List (Action P)) : x ∈ insert y ys ↔ x = y ∨ x ∈ ys := by
    induction ys with
    | nil => simp [insert]
    | cons a b ih =>
      rw [insert]; split <;> simp only [List.mem_cons,ih,or_left_comm]
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [sort,ins,ih,List.mem_cons]

def chronology : List (Action P) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !(time y).before (time x)) && chronology xs

variable (f : Price P)
def play : Reading f → List (Action P) → Option (Reading f)
  | z,[] => some z
  | z,x :: xs => (advance f z x).bind fun y => play y xs

inductive Trace : Reading f → List (Action P) → Reading f → Prop
  | nil (z) : Trace z [] z
  | step {x xs z y w} (next : advance f z x = some y) (tail : Trace y xs w) : Trace z (x :: xs) w

theorem play_exact (z : Reading f) (xs : List (Action P)) (w : Reading f) :
    play f z xs = some w ↔ Trace f z xs w := by
  induction xs generalizing z with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil _
    intro h; cases h; rfl
  | cons x xs ih =>
    constructor
    · intro h
      cases e : advance f z x with
      | none => simp [play,e] at h
      | some y =>
        rw [play,e] at h
        exact .step e ((ih y).mp h)
    intro h
    cases h with
    | step e t => rw [play,e]; exact (ih _).mpr t

theorem integrity {z y : Reading f} {xs : List (Action P)} (h : valid z)
    (trace : Trace f z xs y) : valid y := by
  induction trace with
  | nil => exact h
  | step a _ ih => exact ih (advance_valid _ _ _ _ h a)

variable (t : Moment) (rs : List Reduction)
def tape : Option (List (Action P)) := do
  let ms ← (f.chain.movesThrough t).toOption
  let ps ← (f.chain.base.paymentRows t).toOption
  return sort (ms.map Action.assign ++ ps.map Action.pay ++ rs.map Action.cancel)

def evaluate : Option (Reading f) := do
  let xs ← tape f t rs
  if chronology xs && rs.all (fun x => !t.before x.date) then play f (start f) xs else none

def replay (w : Reading f) :=
  ∃ xs, tape f t rs = some xs ∧ chronology xs = true ∧
    (∀ x ∈ rs, t.before x.date = false) ∧ Trace f (start f) xs w

theorem evaluate_exact (z : Reading f) : evaluate f t rs = some z ↔ replay f t rs z := by
  cases h : tape f t rs with
  | none => simp [evaluate,h,replay]
  | some xs =>
    simp [evaluate,h,replay,List.all_eq_true,← play_exact]
    split <;> simp_all
    intro a b
    obtain ⟨x,hx,c⟩ := ‹chronology xs = true → _› a
    simp [b x hx] at c
theorem replay_valid (z : Reading f) (h : replay f t rs z) : valid z := by
  obtain ⟨_,_,_,_,tr⟩ := h
  exact integrity f (start_valid f) tr
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
