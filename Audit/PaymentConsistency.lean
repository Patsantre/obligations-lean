import Obligations.PaymentAllocation
import Obligations.Consistency

namespace Obligations.Audit.PaymentConsistency
open PaymentAllocation Consistency

structure History where
  balances : Amounts
  paid : Nat
  order : Order

/-- Условия на деньги и остатки до вычисления результата. При пропорции
проверяется представимость обеих долей в единицах учёта. -/
def History.feasible (h : History) : Prop :=
  h.paid ≤ h.balances.total ∧ match h.order with
    | .only .first => h.paid ≤ h.balances.first
    | .only .second => h.paid ≤ h.balances.second
    | .firstThen _ => True
    | .proportional => h.balances.total ∣ h.paid * h.balances.first ∧
                       h.balances.total ∣ h.paid * h.balances.second

theorem allocate_exists (h : History) (ok : h.feasible) :
    ∃ posted, h.order.allocate h.balances h.paid = .ok posted := by
  obtain ⟨b, paid, order⟩ := h
  obtain ⟨room, fits⟩ := ok
  change paid ≤ b.total at room
  cases order with
  | proportional => exact proportionalAllocation_exists b paid room fits.1 fits.2
  | only side =>
    cases side <;> dsimp only at fits <;> simp [Order.allocate, Nat.not_lt_of_ge room, fits]
  | firstThen side =>
    cases side <;> simp [Order.allocate, Nat.not_lt_of_ge room, fits]

inductive Source where | rule | posting

private def amountFor (x : Amounts) : Side → Nat
  | .first => x.first
  | .second => x.second

def distribution : Model History Unit Source Side Nat Amounts where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.feasible
  possible a x := a.history.order.Allows a.history.balances a.history.paid x
  derives a source side n := match source with
    | .rule => ∃ x, a.history.order.Allows a.history.balances a.history.paid x ∧ amountFor x side = n
    | .posting => ∃ v, a.history.order.allocate a.history.balances a.history.paid = .ok v ∧
        amountFor v.val side = n
  satisfies x side n := amountFor x side = n
  gap _ _ := False

theorem distribution_realizable : JointlyRealizable distribution := by
  intro a valid
  obtain ⟨posted, calculation⟩ := allocate_exists a.history valid.2
  refine ⟨posted.val, posted.property, ?_⟩
  intro rule side sum claim
  cases rule with
  | rule =>
    obtain ⟨x, allowed, amount⟩ := claim
    have equal := a.history.order.shares_unique _ _ _ _ posted.property allowed
    exact (congrArg (fun y => amountFor y side) equal).trans amount
  | posting =>
    obtain ⟨other, checked, amount⟩ := claim
    have equal := Except.ok.inj (calculation.symm.trans checked)
    cases equal
    exact amount

theorem distribution_compatible : Compatible distribution :=
  joint_implies_compatible _ distribution_realizable

end Obligations.Audit.PaymentConsistency
