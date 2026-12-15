import Audit.BookCash

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)

def reconciled (a z : Position) (o : ThirdPartyClaims.Outcome P I) :=
  let i := p.tender.contract
  o.money.received.credited = (payment g p).amount ∧
  o.money.received.designated = z.debts i ∧
  o.money.received.otherDebt = z.debts (other i) ∧
  o.money.received.excess + a.surplus i = z.surplus i ∧
  o.money.third.sellerPrincipal = (z.debts i).principal ∧
  o.money.third.acquiredPrincipal =
    ThirdPartyConsistency.acquired p.basis (a.debts i).principal (z.debts i).principal

theorem reconcile (a z : Position) (o : ThirdPartyClaims.Outcome P I)
    (offered : p.handover.cash.day ≤ g.horizon.cut.day)
    (posted : settled g.wires g.profile g.fx a (payment g p) z)
    (v : Witness ThirdPartyClaims.model (assessment g p a) o) :
    reconciled g p a z o := by
  obtain ⟨⟨link,_,_,_,_⟩,parts⟩ := (Family.witness_iff ..).mp v
  let i := p.tender.contract
  let h := (assessment g p a).history.toFile
  have recipient := parts (.paid .recipient) trivial
  have amounts := ThirdPartyReceipt.recipient_exact (ThirdPartyClaims.payment (assessment g p a))
    rfl o.money.received recipient
  have init : ThirdPartyReceipt.initial h = a.debts i := (preserved g.wires a i).1
  have alt : ThirdPartyReceipt.otherOpening h = a.debts (other i) :=
    (preserved g.wires a (other i)).1
  have pri : ThirdPartyReceipt.priority h = (g.wires.opening.charges i).priority :=
    (preserved g.wires a i).2.1
  have gross : ThirdPartyReceipt.gross h = (payment g p).amount := (timing g p offered).2.2
  have eq : ThirdPartyReceipt.posted h = settle g.wires a (payment g p) := by
    rw [ThirdPartyReceipt.posted,init,pri,gross]
    rfl
  have des : o.money.received.designated = z.debts i := by
    rw [amounts.2.1.trans (congrArg PaymentComponents.Settlement.remaining eq),posted.2.1]
    simp [settle,update,payment,i]
  have ne : i ≠ other i := by cases i <;> decide
  refine ⟨amounts.1.trans gross,des,?_,?_,link.2.2.1.trans (congrArg PaymentComponents.Debt.principal des),?_⟩
  · rw [amounts.2.2.1.trans alt,posted.2.1]
    simp [update,payment,show p.tender.contract ≠ other i from ne]
  · rw [amounts.2.2.2.trans (congrArg PaymentComponents.Settlement.unapplied eq),Nat.add_comm]
    unfold settle
    rw [(PaymentComponents.lastInLine ..).2]
    exact posted.2.2.2.2.1.symm
  · have right : o.money.third.acquiredPrincipal =
        ThirdPartyConsistency.acquired p.basis (ThirdPartyReceipt.initial h).principal
          o.money.received.designated.principal := link.2.2.2.2.2.2.2
    rw [right,init,des]

def title (a z : Position) (o : ThirdPartyClaims.Outcome P I) :=
  let h := (assessment g p a).history.toFile
  o.money.third.acquiredPrincipal = 0 ∨
    ∃ account, (ThirdPartyTitle.ledger h).atTime (ThirdPartyReceipt.effective h) = .ok account ∧
      account.finding = .passed ∧ account.holder = p.payer ∧
      account.holderBalance = o.money.third.acquiredPrincipal ∧
      account.retained = (z.debts p.tender.contract).principal ∧ account.discharged = 0 ∧
      account.holderBalance + account.retained = (a.debts p.tender.contract).principal

theorem split (a z : Position) (o : ThirdPartyClaims.Outcome P I)
    (v : Witness ThirdPartyClaims.model (assessment g p a) o)
    (link : reconciled g p a z o) : title g p a z o := by
  rcases ThirdPartyTitle.compatible (history g p a) ⟨stamp g p,0⟩ o v with
    ⟨zero,_⟩|⟨_,_,acct,read,passed,holder,share,kept,dis,_⟩
  · exact .inl zero
  have seller := link.2.2.2.2.1
  refine Or.inr ⟨acct,read,passed,holder,share,kept.trans seller,dis,?_⟩
  have bal := acct.balanced
  rw [dis,Nat.add_zero] at bal
  rw [ClaimTransfer.Account.holderBalance,Nat.sub_add_cancel acct.withinRemaining]
  exact bal.trans (congrArg PaymentComponents.Debt.principal
    (preserved g.wires a p.tender.contract).1)

end Obligations.Audit.BookCash
