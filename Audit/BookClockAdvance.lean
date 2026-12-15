import Audit.BookClockFirst
import Obligations.ReciprocalPerformance
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (j : Journal) (side : Side)

variable (day : Nat) (cal : Calendar) (a : Allowance)

theorem pending :
    fullDay s j side day = none ↔ supplied s j side day ≠ s.total side := by
  constructor
  · intro h eq
    obtain ⟨_,bad,_⟩ := (cut_exact s j side day day).mpr (by simpa using eq)
    rw [h] at bad
    contradiction
  intro h
  cases e : fullDay s j side day with
  | none => rfl
  | some n =>
    obtain ⟨le,f,_⟩ := (first_exact ..).mp e
    exact (h (reached s j side le f)).elim

theorem fixed_after {k n : Nat} (le : day ≤ k) (h : fullDay s j side day = some n) :
    fullDay s j side k = some n := by
  obtain ⟨d,f,g⟩ := (first_exact ..).mp h
  exact (first_exact ..).mpr ⟨Nat.le_trans d le,f,g⟩

theorem journal_agreement (xs : Journal)
    (same : ∀ k, k ≤ day → supplied s j side k = supplied s xs side k) :
    fullDay s j side day = fullDay s xs side day := by
  cases e : fullDay s j side day with
  | none => exact ((pending ..).mpr (by rw [← same _ (Nat.le_refl _)]; exact (pending ..).mp e)).symm
  | some n =>
    obtain ⟨d,f,g⟩ := (first_exact ..).mp e
    apply Eq.symm
    exact (first_exact ..).mpr ⟨d,(same n d).symm.trans f,fun k lt => by
      rw [← same k (by omega)]; exact g k lt⟩

def due := (Deadline.afterFullCounterperformance a).period s j side cal day

theorem advance_dates (n : Nat) (paid : fullDay s j side.other day = some n) :
    due s j side day cal a = .ok (.determined (a.window cal n)) := by
  have observed := (first_exact ..).mp paid
  unfold due Deadline.period
  rw [paid]
  have e : (Trigger.mk (some n) none).dateAsOf day = some n := by
    change (if n ≤ day then some n else none) = some n
    exact if_pos observed.1
  simp [Term.schedule,e]

theorem awaiting :
    due s j side day cal a = .ok .awaitingEvent ↔ supplied s j side.other day ≠ s.total side.other := by
  rw [← pending]
  cases e : fullDay s j side.other day with
  | none => unfold due Deadline.period; rw [e]; exact iff_of_true rfl rfl
  | some n => rw [advance_dates s j side day cal a n e]; simp

/-- Отдельная оговорка о праве отказаться от всего оставшегося
предоставления до полной предоплаты. Иных оснований отказа нет. -/
def deal (last : Nat) : Terms :=
  {deadline := fun x => if x = side then .afterFullCounterperformance a
      else .agreed (.fixed ⟨last,last,Nat.le_refl _⟩),
   calendar := cal, scope := fun _ _ => .untilFull}

theorem refusal_exact (last : Nat) :
    protection s (deal side cal a last) j side .refuse none day =
      .ok ⟨if cal.lastDay last < day ∧ supplied s j side.other day ≠ s.total side.other
        then remaining s j side day else 0,.unnecessary⟩ := by
  have diff : side.other ≠ side := by cases side <;> decide
  have le : supplied s j side.other day ≤ s.total side.other := Nat.min_le_left ..
  have nz : remaining s j side.other day = 0 ↔ supplied s j side.other day = s.total side.other := by
    unfold remaining
    omega
  by_cases late : cal.lastDay last < day <;> simp [late,protection,deal,diff,Deadline.period,Term.schedule,Window.extendEnd,nz,bind,Except.bind,
    pure,Except.pure,Except.mapError]
  all_goals cases e : (cal.lastDay last).decLt day <;> simp_all
  all_goals split <;> simp_all
  split <;> simp_all

end Obligations.Audit.BookClock
