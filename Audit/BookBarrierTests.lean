import Audit.BookOverdueTests
namespace Obligations.Audit.BookBarrier
open Delay BookOverdue BookStaff

def active (a b t : Nat) := (gap a b).status .atEvent (day t) (day 20)

theorem exactInterval (a b t : Nat) :
    active a b t = some (decide (a ≤ t ∧ t < b)) := by
  simp [active,gap,Barrier.status,Barrier.endings,Side.reached,day,Surety.Moment.before]
  by_cases ha : a ≤ t <;> by_cases hb : t < b <;> simp [ha,hb]
  all_goals repeat' first | rfl | omega | split | simp

theorem breaks (a b start loss : Nat) (span : a < b) (period : start < loss) :
    (∃ t, start ≤ t ∧ t < loss ∧ active a b t = some true) ↔ start < b ∧ a < loss := by
  simp only [exactInterval,Option.some.injEq,decide_eq_true_eq]
  exact overlap a b start loss span period
end Obligations.Audit.BookBarrier
