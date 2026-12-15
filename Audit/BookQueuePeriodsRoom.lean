import Audit.BookLivingRegisterComplete
import Audit.BookQueueTests
import Audit.BookImputeTests
namespace Obligations.Audit.BookQueuePeriods
open BookLivingRegister PaymentComponents PaymentAllocation MaintenanceConsistency MaintenancePayments
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def credit (l : Ledger) : Side → Nat
  | .first => l.credited.first
  | .second => l.credited.second

def capacity (a : Award Nat) (s : Side) (d : Nat) :=
  if d < (a.period s).dueDay then 0 else
    match gross a s with
    | .pending _ => 0
    | .known n => (a.period s).collectionCosts + n

theorem increasing (a : Award Nat) (s : Side) (i j : Nat) (h : i ≤ j) :
    capacity a s i ≤ capacity a s j := by
  unfold capacity
  by_cases u : i < (a.period s).dueDay
  · simp [u]
  simp [u,show ¬ j < (a.period s).dueDay by omega]

theorem free (a : Award Nat) (s : Side) (l : Ledger) (d : Nat) (b : Debt)
    (ok : a.remaining l s d = .ok b) :
    b.total = capacity a s d - credit l s := by
  unfold capacity
  split
  next early =>
    simp [Award.remaining,early,pure,Except.pure] at ok
    subst b
    simp [Debt.total]
  next late =>
    cases k : MaintenanceIndexation.installmentAmount a.purpose a.initialAmount (a.period s).method
        (a.period s).amountByTerms (a.period s).rounding with
    | error e => simp [Award.remaining,late,k,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
    | ok n =>
      simp [Award.remaining,late,k,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
      subst b
      simp [gross,k,Except.mapError,tag,Debt.total,Debt.settle,Settlement.payPart,Debt.amount,
        Debt.setAmount,statutory]
      have arith (c n p : Nat) : c-p+(n-(p-c)) = c+n-p := by omega
      cases s <;> exact arith _ _ _

def room (a : Award Nat) (l : Ledger) (d : Nat) (o : Order) (s : Side) : Except Issue Nat := do
  if let .only chosen := o then
    if chosen ≠ s then return 0
    if d < (a.period s).dueDay then throw Issue.advanceNeedsTerms
  return (← a.remaining l s d).total

theorem fits (a : Award Nat) (s : Side) (l : Ledger) (d : Nat) (o : Order) (n : Nat)
    (ok : room a l d o s = .ok n) :
    n ≤ capacity a s d - credit l s := by
  cases k : a.remaining l s d with
  | error e =>
    cases o <;> simp [room,bind,Except.bind,k,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | cases ok; exact Nat.zero_le _
  | ok b =>
    rw [← free a s l d b k]
    cases o <;> simp [room,bind,Except.bind,k,pure,Except.pure] at ok
    repeat' split at ok
    all_goals first | contradiction | omega | cases ok; simp

end Obligations.Audit.BookQueuePeriods
