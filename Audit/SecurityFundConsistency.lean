import Obligations.SecurityPayment
import Obligations.Consistency

namespace Obligations.Audit.SecurityFundConsistency
open SecurityPayment Consistency

structure Entry (K P : Type) where
  state : State K P
  terms : Terms K P
  id : K
  debt : DebtAccount K P
  maximum : Nat

variable [DecidableEq K] [DecidableEq P]
private def ready (e : Entry K P) : Prop :=
  e.state.debts.lookup e.id = some e.debt ∧ e.debt.debt.id = e.id ∧
  e.debt.inPosition ≤ e.debt.directlyPaid + e.debt.fromFund + e.debt.dischargedOtherwise

private def debited (e : Entry K P) :=
  if eligibleDebt e.terms e.debt.debt then min e.state.fund.held (min e.maximum e.debt.remaining) else 0

/-- Все встречные величины определены независимо по исходному состоянию. -/
private def balances (e : Entry K P) (next : State K P) : Prop :=
  ∃ d, next.debts.lookup e.id = some d ∧
    d.remaining + debited e = e.debt.remaining ∧ d.outstanding + debited e = e.debt.outstanding ∧
    next.fund.held + debited e = e.state.fund.held ∧ next.fund.used = e.state.fund.used + debited e ∧
    next.refund e.terms = e.state.refund e.terms

inductive Finding (K P : Type) where
  | posted (state : State K P)
  | used (n : Nat)
  | remaining (id : K) (due full : Nat)
  | otherAsset (original : State K P)

def model : Model (Entry K P) Unit Unit Unit (Finding K P) (State K P) where
  admissible a := ready a.history
  possible a := balances a.history
  derives a _ _ result := let e := a.history
    match result with
    | .posted s => s = e.state.applyCredit e.terms e.id e.maximum
    | .used n => n = e.state.fund.used + debited e
    | .remaining id due full => id = e.id ∧ due + debited e = e.debt.remaining ∧ full + debited e = e.debt.outstanding
    | .otherAsset original => e.debt.debt.asset ≠ e.terms.asset ∧ original = e.state
  satisfies o _ result := match result with
    | .posted s => s = o
    | .used n => o.fund.used = n
    | .remaining id due full => ∃ d, o.debts.lookup id = some d ∧ d.remaining = due ∧ d.outstanding = full
    | .otherAsset original => o = original
  gap _ _ := False

theorem credit_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a ⟨found,key,overlap⟩
  let e := a.history
  let next := e.state.applyCredit e.terms e.id e.maximum
  have bal : balances e next := creditBalances _ _ _ _ _ found key overlap
  refine ⟨next,bal,?_⟩
  obtain ⟨d,hd,due,full,_,used,_⟩ := bal
  intro _ _ f rule
  cases f with
  | posted s => exact rule
  | used n => exact used.trans rule.symm
  | remaining id n m =>
    change id = e.id ∧ n + debited e = e.debt.remaining ∧ m + debited e = e.debt.outstanding at rule
    exact ⟨d,rule.1.symm ▸ hd,by omega,by omega⟩
  | otherAsset original => exact (otherAssetIsPreserved _ _ _ _ _ found rule.1).trans rule.2.symm

theorem credit_compatible : Compatible (model (K := K) (P := P)) := joint_implies_compatible _ credit_realizable

end Obligations.Audit.SecurityFundConsistency
