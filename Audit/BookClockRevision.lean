import Audit.BookClockDemand
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm
variable (t : Trigger) (day : Nat) (cal : Calendar) (a : Allowance)

def actual (t : Trigger) := Trigger.mk t.occurredOn none
def effective (date : Option Nat) (day : Nat) :=
  date.bind fun k => if k ≤ day then some k else none

theorem revision :
    t.dateAsOf day ≠ (actual t).dateAsOf day ↔
      ∃ r, t.ruling = some r ∧ r.availableOn ≤ day ∧
        effective r.recognizedOccurrence day ≠ effective t.occurredOn day := by
  cases h : t.ruling with
  | none => simp [Trigger.dateAsOf,h,actual]
  | some r =>
    simp only [Trigger.dateAsOf,h,actual,Option.some.injEq,exists_eq_left,exists_eq_right]
    by_cases v : r.availableOn ≤ day
    · rw [if_pos v]
      exact ⟨fun ne => ⟨r,rfl,v,ne⟩,by rintro ⟨_,rfl,_,ne⟩; exact ne⟩
    simp [v]

def period (a : Allowance) (cal : Calendar) (date : Option Nat) :=
  date.elim Schedule.awaitingEvent (fun k => .determined (a.window cal k))

theorem injective (x y : Option Nat) :
    period a cal x = period a cal y ↔ x = y := by
  cases x <;> cases y <;> cases a <;>
    simp [period,Allowance.window,Window.extendEnd] <;> intro e <;> rw [e]

theorem revised_period :
    (Term.afterEvent t a).schedule cal day ≠ (Term.afterEvent (actual t) a).schedule cal day ↔
      ∃ r, t.ruling = some r ∧ r.availableOn ≤ day ∧
        effective r.recognizedOccurrence day ≠ effective t.occurredOn day := by
  rw [← revision]
  exact not_congr (injective cal a _ _)

def endAt (u : Trigger) (day : Nat) (cal : Calendar) (a : Allowance) :=
  (u.dateAsOf day).map fun k => (a.window cal k).last

theorem end_only (x y count : Nat) (pos : 0 < count) (le : x ≤ y)
    (hx : (actual t).dateAsOf day = some x) (hy : t.dateAsOf day = some y) :
    (endAt t day cal (.calendarDays count pos) =
      endAt (actual t) day cal (.calendarDays count pos) ∧
      (Term.afterEvent t (.calendarDays count pos)).schedule cal day ≠
        (Term.afterEvent (actual t) (.calendarDays count pos)).schedule cal day) ↔
      x < y ∧ ∀ k, x+count ≤ k → k < y+count → k ∈ cal.closedDays := by
  rw [revised_period,← revision,hy,hx,← same_end cal (by omega : x+count ≤ y+count)]
  simp [endAt,hx,hy,Allowance.window,Window.extendEnd]
  exact ⟨fun h => ⟨by omega,h.1.symm⟩,fun h => ⟨h.2.symm,by omega⟩⟩

end Obligations.Audit.BookClock
