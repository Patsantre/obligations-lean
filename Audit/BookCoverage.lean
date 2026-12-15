import Audit.ConfirmedCoverage

namespace Obligations.Audit.BookCoverage
open Delay Discharge ConfirmedCoverage PortionPartitionConsistency
open Surety (Moment)
open Subsidiary (Portion)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (b : Book K P) (k : Target K P) (cut seen : Moment)

theorem covered_le (p : Portion) (xs : List Portion) : p.covered xs ≤ p.hi - p.lo := by
  rw [covered_exact]
  generalize p.hi - p.lo = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unitSum]
    split <;> omega

theorem read (n : Nat) (ok : b.remaining k cut seen = .ok n) :
    ∃ d c v, b.findDuty k = .ok d ∧ b.history k cut seen = .ok c ∧
      c.position d.case.whole cut seen = .ok v ∧ v.outstanding = n := by
  unfold Book.remaining at ok
  cases f : b.findDuty k with
  | error => simp [f,bind,Except.bind] at ok
  | ok d =>
    have whole : d.range .whole = .ok d.case.whole := by simp [Duty.range,Case.whole]
    cases h : b.history k cut seen with
    | error => simp [f,h,bind,Except.bind] at ok
    | ok c =>
      cases p : c.position d.case.whole cut seen with
      | error => simp [f,h,whole,p,bind,Except.bind] at ok
      | ok v =>
        simp only [f,h,whole,p,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
        exact ⟨d,c,v,rfl,rfl,p,ok⟩

def ended (c : Case K P) (cut seen : Moment) := c.whole.covered (closed c cut seen)

theorem balance (d : Duty K P) (c : Case K P) (n : Nat)
    (clock : seen.before cut = false) (plain : Plain d.case cut)
    (found : b.findDuty k = .ok d) (history : b.history k cut seen = .ok c)
    (ok : b.remaining k cut seen = .ok n) :
    n + ended c cut seen = d.case.schedule.units := by
  obtain ⟨d',c',v,f,h,p,rfl⟩ := read b k cut seen n ok
  have eqd := Except.ok.inj (f.symm.trans found)
  have eqc := Except.ok.inj (h.symm.trans history)
  subst d' c'
  have frame := (b.history_preserves_facts k d cut seen c found history).2
  have clean : Plain c cut := by rw [frame]; exact plain
  have complete : c.schedule.completeThrough.before cut = false := by rw [frame]; simp [Moment.before]
  have same : c.schedule.units = d.case.schedule.units := by rw [frame]
  have whole : c.whole = d.case.whole := by simp [Case.whole,same]
  rw [← whole] at p
  have size := amount c cut seen clean c.whole v clock complete (Nat.zero_le _) (Nat.le_refl _) p
  have bound := covered_le c.whole (closed c cut seen)
  unfold ended
  rw [size,Nat.sub_add_cancel bound]
  simp [Case.whole,same]

theorem head (d : Duty K P) (ds : List (Duty K P)) (e : Duty K P)
    (rows : b.duties = d :: ds) (ok : b.findDuty d.target = .ok e) : d = e := by
  unfold Book.findDuty at ok
  rw [rows] at ok
  cases rest : ds.filter (·.target == d.target) <;>
    simp [List.filter,rest,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  exact ok

end Obligations.Audit.BookCoverage
