import Obligations.Consistency
import Obligations.ThirdPartyPayment

namespace Obligations.Audit.ThirdPartyConsistency
open ThirdPartyPayment RecipientPayment DesignatedPayment PaymentAllocation PaymentComponents Consistency

variable {K P I : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]

structure History (t : Tender s) where
  payment : ThirdPayment t
  basis : SarbashBasis

def acquired (b : SarbashBasis) (before after : Nat) : Nat :=
  match b with
  | .agreedGift | .dischargesOwnDebt => 0
  | .independentUncompensatedInterest => before - after

def payerClaim (p : ThirdPayment t) (amount : Nat) : PayerPosition P (SaleAct I) :=
  .statutoryClaim ((Money.paymentDuty s.buyer p.payer SaleAct.fromKopecks amount).map
    fun duty => ⟨duty,(s.contract t.contract).dueDay,.pending⟩)

inductive Finding (P I : Type) where
  | seller (remaining : Nat)
  | payer (position : PayerPosition P (SaleAct I))

structure Outcome (P I : Type) where
  sellerPrincipal : Nat
  acquiredPrincipal : Nat
  payerPosition : PayerPosition P (SaleAct I)

def paymentModel : Model (History t) Unit Unit Unit (Finding P I) (Outcome P I) where
  admissible a := a.knownThrough.before a.cut = false ∧
    a.history.payment.internalBasis = a.history.basis.internal
  possible a o :=
    let original := (a.history.payment.file.opening.debt t.contract).principal
    o.payerPosition = payerClaim a.history.payment o.acquiredPrincipal ∧ o.sellerPrincipal ≤ original ∧ o.acquiredPrincipal = acquired a.history.basis original o.sellerPrincipal ∧
    (a.history.basis = .independentUncompensatedInterest → o.sellerPrincipal + o.acquiredPrincipal = original)
  derives a _ _ f := match f with
    | .seller n => ((a.history.payment.file.asOf a.cut.day).map fun r =>
        (r.after.debt t.contract).principal) = .ok n
    | .payer right => ((a.history.payment.positionAt a.cut.day).map Prod.snd) = .ok right
  satisfies o _ f := match f with
    | .seller n => o.sellerPrincipal = n
    | .payer right => o.payerPosition = right
  gap _ _ := False

theorem payment_realizable : JointlyRealizable (paymentModel (t := t)) := by
  intro a valid
  let p := a.history.payment
  let day := a.cut.day
  let d := p.file.opening.debt t.contract
  have booked : ∃ r, p.file.asOf day = .ok r ∧ (r.after.debt t.contract).principal ≤ d.principal := by
    cases hv : p.file.handover.visibleCredit day with
    | none => exact ⟨⟨p.file.opening,0⟩, by simp [PaymentFile.asOf,hv], Nat.le_refl _⟩
    | some e =>
      have posted := receivedGoesToDesignatedDebt p.file day e hv
      cases hr : p.file.asOf day with
      | error err => simp [hr,Except.map] at posted
      | ok r =>
        simp [hr,Except.map] at posted
        exact ⟨r,rfl,by rw [posted.1]; exact remainingPrincipalBound _ _ _⟩
  obtain ⟨r,hr,bound⟩ := booked
  let after := (r.after.debt t.contract).principal
  let amt := acquired a.history.basis d.principal after
  refine ⟨⟨after,amt,payerClaim p amt⟩, ⟨rfl,bound,rfl,?_⟩,?_⟩
  · intro independent
    change after + acquired a.history.basis d.principal after = d.principal
    rw [independent]
    change after + (d.principal - after) = d.principal
    change after ≤ d.principal at bound
    omega
  · intro _ _ f proof
    cases f with
    | seller n =>
      change ((p.file.asOf day).map _) = .ok n at proof
      simpa [hr,Except.map] using proof
    | payer right =>
      change ((p.positionAt day).map Prod.snd) = .ok right at proof
      have basis : p.internalBasis = a.history.basis.internal := valid.2
      cases b : a.history.basis <;>
        simpa [ThirdPayment.positionAt,hr,Except.map,bind,Except.bind,pure,Except.pure,
          basis,b,SarbashBasis.internal,InternalBasis.principalPosition,
          payerClaim,amt,acquired,Money.paymentDuty,after,d,paymentModel] using proof

theorem payment_compatible : Compatible (paymentModel (t := t)) :=
  joint_implies_compatible _ payment_realizable

end Obligations.Audit.ThirdPartyConsistency
