import Audit.BookClockRevision
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm

/-- С. 63. Нижняя и верхняя оценки допустимой задержки выдачи.
Время отсчитывается в целых минутах от оплаты. -/
structure Estimate where
  low : Nat
  high : Nat
  valid : low ≤ high

variable (b : Estimate) (elapsed : Nat)

def overdue : Option Bool :=
  if b.high < elapsed then some true else if elapsed ≤ b.low then some false else none

theorem late :
    overdue b elapsed = some true ↔ ∀ n, b.low ≤ n → n ≤ b.high → n < elapsed := by
  have v := b.valid
  unfold overdue
  split
  · exact iff_of_true rfl (fun n _ _ => by omega)
  split <;> simp <;> exact ⟨b.high,v,Nat.le_refl _,by omega⟩

theorem timely :
    overdue b elapsed = some false ↔ ∀ n, b.low ≤ n → n ≤ b.high → elapsed ≤ n := by
  have v := b.valid
  unfold overdue
  split
  · simp
    exact ⟨b.low,Nat.le_refl _,v,by omega⟩
  split
  · exact iff_of_true rfl (fun n _ _ => by omega)
  simp
  exact ⟨b.low,Nat.le_refl _,v,by omega⟩

theorem undecided :
    overdue b elapsed = none ↔
      ∃ x y, b.low ≤ x ∧ x ≤ b.high ∧ b.low ≤ y ∧ y ≤ b.high ∧ x < elapsed ∧ elapsed ≤ y := by
  have v := b.valid
  constructor
  · intro h
    exact ⟨b.low,b.high,Nat.le_refl _,v,v,Nat.le_refl _,by
      unfold overdue at h; split at h <;> simp_all <;> omega⟩
  rintro ⟨x,y,_,_,_,_,_,_⟩
  unfold overdue
  split <;> try split
  all_goals first | rfl | omega

theorem vending {P A : Type} (duty : Obligation P A) (paid : Nat)
    (limit : b.high < 30) :
    overdue b 30 = some true ∧
    ¬ DatedDutyLateAtClose ⟨duty,(Allowance.immediate.window {} paid).last,.pending⟩ paid :=
  ⟨by simp [overdue,limit],finalDayNotLate _⟩

end Obligations.Audit.BookClock
