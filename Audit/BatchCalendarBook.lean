import Audit.BatchCalendar

namespace Obligations.Audit.BatchCalendarBook
open Discharge BatchCalendar BatchTimeline BatchPayments
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (cal : CalendarBook P) (k : Debt P) (b : Ledger P)

theorem mapped (c : Ledger P) (f : Duty String P → Duty String P)
    (ds : c.duties = b.duties.map f) (stable : ∀ d, (f d).target = d.target)
    (d : Duty String P) (found : b.findDuty k = .ok d) : c.findDuty k = .ok (f d) := by
  have eq (xs : List (Duty String P)) :
      (xs.map f).filter (·.target == k) = (xs.filter (·.target == k)).map f := by
    induction xs with
    | nil => rfl
    | cons h t ih =>
      cases test : h.target == k <;> simp [List.filter,stable,test,ih]
  unfold Book.findDuty
  rw [ds,eq]
  cases h : b.duties.filter (·.target == k) with
  | nil => simp [Book.findDuty,h] at found
  | cons y ys =>
    cases ys with
    | cons => simp [Book.findDuty,h] at found
    | nil =>
      simp [Book.findDuty,h,pure,Except.pure] at found
      subst y
      rfl

theorem after_payments (es : List (Event P)) (rs : List Answer) (valid : scheduled cal k b) :
    scheduled cal k (updateBook b es rs) := by
  induction es generalizing b rs with
  | nil => exact valid
  | cons e tail ih =>
    cases rs with
    | nil => exact valid
    | cons x rest =>
      obtain ⟨d,h,start,due⟩ := valid
      exact ih (write b e x) rest ⟨_,mapped k b (write b e x) (record e x) rfl (fun _ => rfl) d h,start,due⟩

theorem after_offsets (ns : Notices P) (known : Moment) (l : Setoff.Result P)
    (run : Setoff.evaluate b ns known = .ok l) (valid : scheduled cal k b) :
    scheduled cal k l.book := by
  obtain ⟨d,h,start,due⟩ := valid
  rw [Setoff.evaluate_preserves_book _ _ _ _ run]
  let cap := fun (t : Duty String P) =>
    let s := t.case.schedule
    {t with case := {t.case with schedule := {s with completeThrough := if known.before s.completeThrough then known else s.completeThrough}}}
  exact ⟨_,mapped k b {b.throughDate known with records := l.book.records} cap rfl (fun _ => rfl) d h,start,due⟩

theorem shape (valid : scheduled cal k b) (cut known : Moment) (c : Delay.Case String P)
    (read : b.history k cut known = .ok c) :
    c.schedule.opens = ⟨(cal.terms k).arose,0⟩ ∧
    c.schedule.due = [⟨⟨(window cal k).last+1,0⟩,c.schedule.units⟩] := by
  obtain ⟨d,h,start,due⟩ := valid
  rw [(Book.history_preserves_facts _ _ _ _ _ _ h read).2]
  exact ⟨start,due⟩

theorem zero (schedule : Delay.Schedule String P)
    (due : schedule.due = [⟨⟨(window cal k).last+1,0⟩,schedule.units⟩])
    (day order : Nat) (early : day ≤ (window cal k).last) :
    let part := (schedule.portions .atEvent ⟨day,order⟩).2
    part.hi - part.lo = 0 := by
  have skip : Delay.Side.reached .atEvent ⟨day,order⟩ ⟨(window cal k).last+1,0⟩ = false := by
    simp [Delay.Side.reached,Moment.before,Nat.lt_succ_of_le early]
  simp only [Delay.Schedule.portions,due]
  apply Nat.sub_eq_zero_of_le
  apply Nat.max_le.mpr
  refine ⟨Nat.le_refl _,?_⟩
  apply Nat.le_trans (Nat.min_le_right ..)
  change (if Delay.Side.reached .atEvent ⟨day,order⟩ ⟨(window cal k).last+1,0⟩ then
    0 + schedule.units else 0) ≤ _
  rw [skip]
  exact Nat.zero_le _

theorem before_due (valid : scheduled cal k b) (cut known : Moment) (c : Delay.Case String P)
    (read : b.history k cut known = .ok c) (day order : Nat) (early : day ≤ (window cal k).last) :
    let part := (c.schedule.portions .atEvent ⟨day,order⟩).2
    part.hi - part.lo = 0 := by
  have due := (shape _ _ _ valid cut known c read).2
  exact zero cal k c.schedule due day order early

end Obligations.Audit.BatchCalendarBook
