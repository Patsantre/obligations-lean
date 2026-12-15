import Audit.BookProbateEstate
namespace Obligations.Audit.BookProbate
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)

def charge (v : Nat) := (StatutoryDebt.Holder.mk "наследник" (.estate (some v))).amount 80 35

def finishCharge (n : Nat) : StatutoryDebt.Balance String Nat :=
  ⟨.passed,some ⟨11,0⟩,80,some (min 80 (0+n)),(Money.paymentDuty "наследник" "Ц" id n).toList⟩

open Lean Meta Elab Tactic in
theorem isolate (v : Nat) : readAt (some v) = (charge v).map finishCharge := by
  -- Expose the three Except matches around Holder.amount. The kernel checks
  -- the replacement by definitional equality before the case split.
  run_tac
    let goal ← getMainGoal
    let t ← getMainTarget
    let lhs ← whnf t.appFn!.appArg!
    let rows ← whnf lhs.getAppArgs[3]!
    let step ← whnf rows.getAppArgs[3]!
    let cost := t.appArg!.getAppArgs[4]!
    let replace (e x : Expr) := mkAppN e.getAppFn (e.getAppArgs.set! 3 x)
    let body := replace lhs (replace rows (replace step cost))
    replaceMainGoal [← goal.change (← mkEq body t.appArg!)]
  cases h : charge v with
  | error => rfl
  | ok n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [decide_eq_true (show n+1 > 0 by omega)]
      rfl

end Obligations.Audit.BookProbate
