import Audit.BookClockAdvance
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm UnilateralExercise
variable (cal : Calendar)

theorem ordered {x y : Nat} (le : x ≤ y) : cal.lastDay x ≤ cal.lastDay y := by
  obtain ⟨_,_,all⟩ := cal.firstOpenAtOrAfter x
  obtain ⟨lo,openDay,_⟩ := cal.firstOpenAtOrAfter y
  exact Nat.le_of_not_gt (fun lt => openDay (all _ (Nat.le_trans le lo) lt))

theorem same_end {x y : Nat} (le : x ≤ y) :
    cal.lastDay x = cal.lastDay y ↔ ∀ k, x ≤ k → k < y → k ∈ cal.closedDays := by
  obtain ⟨_,openDay,all⟩ := cal.firstOpenAtOrAfter x
  have lo := (cal.firstOpenAtOrAfter y).1
  constructor
  · intro eq k a b
    exact all k a (by omega)
  intro h
  have late : y ≤ cal.lastDay x :=
    Nat.le_of_not_gt (fun lt => openDay (h _ (cal.firstOpenAtOrAfter x).1 lt))
  exact Nat.le_antisymm (ordered cal le)
    (Nat.le_of_not_gt (fun lt => openDay ((cal.firstOpenAtOrAfter y).2.2 _ late lt)))

variable (d : Delivery) (day reasonable : Nat)
def observed (d : Delivery) (day : Nat) :=
  d.day.bind fun k => if k ≤ day then some k else none

theorem demand_schedule (a : Allowance) :
    (Term.onDemand d a).schedule cal day =
      (observed d day).elim .awaitingDemand (fun n => .determined (a.window cal n)) := rfl

theorem inactive (a : Allowance) (offered refused displaced : Bool) :
    (Term.onDemand d a).creditorDelayOnRefusal day reasonable displaced offered refused = true ↔
      reasonable < day ∧ displaced = false ∧ offered = true ∧ refused = true ∧
      (Term.onDemand d a).schedule cal day = .awaitingDemand := by
  have e : (Term.onDemand d a).mayInsistOnAcceptance day reasonable displaced =
      (!displaced && decide (reasonable < day) && (observed d day).isNone) := rfl
  rw [Term.creditorDelayOnRefusal,e,demand_schedule]
  cases observed d day <;> simp [and_assoc,and_left_comm,and_comm]

theorem allowances (n : Nat) (known : observed d day = some n) :
    (Term.onDemand d generalDemand).schedule cal day =
      (Term.onDemand d loanDemand).schedule cal day ↔
      ∀ k, n + 7 ≤ k → k < n + 30 → k ∈ cal.closedDays := by
  rw [demand_schedule,demand_schedule,known,← same_end cal (by omega : n + 7 ≤ n + 30)]
  simp [generalDemand,loanDemand,Allowance.window,Window.extendEnd]

theorem no_backdating (a : Allowance) (later : Nat) (h : d.day = some later) (future : day < later) :
    (Term.onDemand d a).schedule cal day = .awaitingDemand ∧
    (Term.onDemand d a).schedule cal later = .determined (a.window cal later) := by
  simp [demand_schedule,observed,h,Nat.not_le_of_lt future]

end Obligations.Audit.BookClock
