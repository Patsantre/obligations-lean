import Audit.BookPayerDates
namespace Obligations.Audit.BookPayer
open Consistency Composition

open RecipientPayment PaymentAllocation ThirdPartyPayment ThirdPartyConsistency
open PaymentComponents BookReceipt PerformanceCostConsistency
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

variable [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyConsistency.History t) (r : Route) (day : Nat)

def entry : Assessment (ThirdPartyConsistency.History t) Unit :=
  let f := {h.payment.file with handover := snapshot r day t}
  ⟨⟨{h.payment with file := f},h.basis⟩,⟨day,0⟩,⟨day,0⟩,()⟩

def holdings :=
  shares (h.payment.file.opening.debt t.contract) (credit r day t)
    (h.payment.file.opening.charges t.contract).priority h.basis

theorem buyer_balance (o : Outcome P I) (w : Witness paymentModel (entry h r day) o) :
    o.sellerPrincipal = (holdings h r day).original ∧
    o.acquiredPrincipal = (holdings h r day).performer ∧
    o.payerPosition = payerClaim h.payment o.acquiredPrincipal := by
  have seller : o.sellerPrincipal = (holdings h r day).original := by
    apply w.2 () () (.seller _)
    let f := (entry h r day).history.payment.file
    change ((f.asOf day).map fun u => (u.after.debt t.contract).principal) = _
    have cr : f.handover.credited day = credit r day t := snapshot_exact r day t
    unfold holdings
    rw [← cr]
    cases ev : f.handover.visibleCredit day with
    | none =>
      have zero : f.handover.credited day = 0 := by simp [Handover.credited,ev]
      rw [zero]
      simp only [PaymentFile.asOf,ev,Except.map,shares]
      have eq := component_balance (h.payment.file.opening.debt t.contract) 0
        (h.payment.file.opening.charges t.contract).priority .principal
      simp [Debt.amount] at eq
      rw [eq]
      rfl
    | some e =>
      have amount : f.handover.credited day = e.amount := by simp [Handover.credited,ev]
      rw [amount]
      have booked := receivedGoesToDesignatedDebt f day e ev
      cases res : f.asOf day with
      | error => simp [res,Except.map] at booked
      | ok u =>
        simp [res,Except.map] at booked
        simp only [Except.map,booked.1]
        rfl
  refine ⟨seller,?_,w.1.1⟩
  exact w.1.2.2.1.trans (congrArg (acquired h.basis (h.payment.file.opening.debt t.contract).principal) seller)

theorem history_exists (basis : h.payment.internalBasis = h.basis.internal) :
    ∃ os : Nat → Outcome P I, ∀ k, Witness paymentModel (entry h r k) (os k) := by
  have one (k : Nat) : ∃ o, Witness paymentModel (entry h r k) o := by
    apply payment_realizable
    exact ⟨by change Surety.Moment.before ⟨k,0⟩ ⟨k,0⟩ = false; simp [Surety.Moment.before],basis⟩
  exact ⟨fun k => (one k).choose,fun k => (one k).choose_spec⟩

theorem agreement (x y : Nat → Outcome P I)
    (hx : ∀ k, Witness paymentModel (entry h r k) (x k))
    (hy : ∀ k, Witness paymentModel (entry h (broad r) k) (y k)) :
    (∀ k, (x k).acquiredPrincipal = (y k).acquiredPrincipal) ↔
      (x r.cash.day).acquiredPrincipal = (y r.cash.day).acquiredPrincipal := by
  simp only [fun k => (buyer_balance _ _ _ _ (hx k)).2.1,
    fun k => (buyer_balance _ _ _ _ (hy k)).2.1,holdings]
  exact at_handover ..

end Obligations.Audit.BookPayer
