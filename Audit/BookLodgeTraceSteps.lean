import Audit.BookPriorityClaimTests
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

inductive Stage where
  | held | creditor | debtor | collected | returned | disputed
  deriving DecidableEq, Repr

def state (d : Cash v day) := match d.phase with
  | .held => Stage.held
  | .creditorApplied => .creditor
  | .debtorApplied => .debtor
  | .disputed => .disputed
  | .collected .. => .collected
  | .returned .. => .returned

def advance (s : Stage) (e : Event) : Option Stage :=
  match e with
  | .notifyCreditor => some s
  | .creditorAsks => match s with
    | .held | .creditor => some .creditor
    | .debtor => some .debtor
    | _ => none
  | .debtorAsks => match s with
    | .held | .creditor | .debtor => some .debtor
    | _ => none
  | .payCreditor => if s = .creditor then some .collected else none
  | .refundDebtor => if s = .debtor then some .returned else none

abbrev Rows := List (Nat × Event)
def trace (last : Nat) (s : Stage) : Rows → Option Stage
  | [] => some s
  | (t,e)::xs => if last ≤ t then (advance s e).bind (fun u => trace t u xs) else none

theorem single (d : Cash v day) (book : d.edition = .book2016) (t : Nat) (e : Event) :
    (d.step t e).toOption.map state =
      if d.lastDay ≤ t then advance (state d) e else none := by
  by_cases order : d.lastDay ≤ t
  · cases h : d.phase <;> cases e <;>
      simp [Entry.step,order,book,h,bind,Except.bind,pure,Except.pure,Except.toOption,state,advance]
  simp [Entry.step,order,Except.toOption]

theorem clock (d q : Cash v day) (t : Nat) (e : Event) (h : d.step t e = .ok q) :
    q.lastDay = t ∧ q.notified = (d.notified || decide (e = .notifyCreditor)) := by
  by_cases order : d.lastDay ≤ t
  · cases p : d.phase <;> cases e <;>
      simp [Entry.step,order,p,bind,Except.bind,pure,Except.pure] at h <;>
      try (cases h; simp)
    all_goals split at h <;> try split at h
    all_goals cases h <;> simp
  simp [Entry.step,order] at h

theorem projects (d : Cash v day) (book : d.edition = .book2016) (xs : Rows) :
    (replay d xs).toOption.map state = trace d.lastDay (state d) xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨t,e⟩ := row
    have eq := single d book t e
    rw [replay,trace]
    cases h : d.step t e with
    | error err =>
      rw [h] at eq
      split <;> simp_all [Except.toOption,Except.bind]
      rw [← eq]; rfl
    | ok q =>
      have l := (clock d q t e h).1
      have u : replay d [(t,e)] = .ok q := by simp [replay,h,Except.bind]
      have edition := (preserved u).2.1.trans book
      rw [h] at eq
      split <;> simp_all [Except.toOption,Except.bind]
      rw [← eq]; rfl

end Obligations.Audit.BookLodgeTrace
