import Audit.BookCreditorCutsComplete
import Audit.BookLodgeTraceTests
namespace Obligations.Audit.BookDepositCuts
open Deposit BookLodging BookLodgeTrace SubstitutePerformance
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {v : Venue} {day n face : Nat}

def stamp (d : Cash v day) : Option (Nat × Event) :=
  match d.phase with
  | .collected k _ => some (k,.payCreditor)
  | .returned k _ => some (k,.refundDebtor)
  | _ => none

def movement (e : Event) := e = .payCreditor ∨ e = .refundDebtor

theorem update (d q : Cash v day) (k : Nat) (e : Event) (h : d.step k e = .ok q)
    (z : Nat × Event) (pay : movement z.2) :
    stamp q = some z ↔ stamp d = some z ∨ (k,e) = z := by
  obtain ⟨a,b⟩ := z
  rcases pay with p|p <;> change b = _ at p <;> subst b
  all_goals
    by_cases order : d.lastDay ≤ k
    · cases w : d.phase <;> cases e <;>
        simp [Entry.step,order,w,bind,Except.bind,pure,Except.pure] at h <;>
        try (cases h; simp [stamp,w])
      all_goals split at h <;> try split at h
      all_goals cases h <;> simp [stamp,w]
    simp [Entry.step,order] at h

theorem stamps (d q : Cash v day) (xs : Rows) (h : replay d xs = .ok q)
    (z : Nat × Event) (pay : movement z.2) :
    stamp q = some z ↔ stamp d = some z ∨ z ∈ xs := by
  induction xs generalizing d with
  | nil => cases h; simp
  | cons row xs ih =>
    obtain ⟨k,e⟩ := row
    cases a : d.step k e with
    | error err => simp [replay,a,Except.bind] at h
    | ok r =>
      rw [ih r (by simpa [replay,a,Except.bind] using h),update d r k e a z pay]
      simp [or_assoc,eq_comm]

def recorded (xs : Rows) (d : Cash v day) :=
  ∀ k e, movement e → (stamp d = some (k,e) ↔ (k,e) ∈ xs)

theorem exactLog (f : File) (q : Cash f.venue f.lodged) (h : calculate f = some q) :
    q.principal = f.principal ∧ recorded f.events q := by
  unfold calculate at h
  cases a : lodge .book2016 .money f.venue f.basis f.lodged f.principal with
  | none => simp [a] at h
  | some d =>
    have init : stamp d = none ∧ d.principal = f.principal := by
      unfold lodge at a
      split at a
      · cases a; exact ⟨rfl,rfl⟩
      contradiction
    have r : replay d f.events = .ok q := by
      cases z : replay d f.events <;> simp [a,z,Except.toOption] at h
      rw [h]
    refine ⟨(preserved r).1.trans init.2,fun k e m => ?_⟩
    simpa [init.1] using stamps d q _ r (k,e) m

end Obligations.Audit.BookDepositCuts
