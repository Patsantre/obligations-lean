import Audit.BookEarlyReplay
import Audit.BookClockTests
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PerformanceTerm TimingOfSale EarlyPerformanceConsistency

structure Grounds where
  restriction : Option Source315 := none
  permission : Option CommercialPermission := none

/-- Отдельные реконструкции для связи с предпринимательской деятельностью
только одной стороны. Источники уже проверены для каждого режима. -/
def policy (g : Grounds) (parties : BookTerms.Parties) (either : Bool) :=
  if (parties.actor && parties.other) || (either && (parties.actor || parties.other))
    then EarlyPolicy.betweenBusinesses g.permission else .ordinary g.restriction

variable (g : Grounds) (parties : BookTerms.Parties) (w : Window) (day : Nat)

theorem permission_split :
    (policy g parties false).permits ≠ (policy g parties true).permits ↔
      parties.actor ≠ parties.other ∧ g.restriction.isSome = g.permission.isSome := by
  rcases parties with ⟨x,y⟩
  cases x <;> cases y <;> cases a : g.restriction <;> cases b : g.permission <;>
    simp [policy,EarlyPolicy.permits,a,b]

theorem timing_diff (p q : EarlyPolicy) :
    classify w p day ≠ classify w q day ↔ day < w.first ∧ p.permits ≠ q.permits := by
  by_cases e : day < w.first <;> cases a : p.permits <;> cases b : q.permits <;>
    simp [classify,e,a,b]

def timing : Option TenderTiming :=
  let x := classify w (policy g parties false) day
  let y := classify w (policy g parties true) day
  if x = y then some x else none

theorem timing_gap :
    timing g parties w day = none ↔ day < w.first ∧
      parties.actor ≠ parties.other ∧ g.restriction.isSome = g.permission.isSome := by
  rw [← permission_split,← timing_diff]
  simp [timing]

theorem common_period (p : EarlyPolicy) :
    classify w p day = .withinPeriod ↔ w.first ≤ day ∧ day ≤ w.last := by
  unfold classify
  repeat' split
  all_goals simp_all <;> omega

end Obligations.Audit.BookEarly
