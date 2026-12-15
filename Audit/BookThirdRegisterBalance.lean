import Audit.BookThirdRegisterMethods
import Audit.BookReceiveRegisterComplete
namespace Obligations.Audit.BookThirdRegister
open ThirdPartyPayment BookPayer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open ThirdPartyConsistency PaymentComponents BookFill.ChargeTests BookReceipt
open Consistency Composition

def opening := (historyAt counter).payment.file.opening
def debt := opening.debt .first
def order := (opening.charges .first).priority

def history (v : Version) : History (BookCash.target counter.cash counter.before) :=
  ⟨{(historyAt counter).payment with
      offer := offer v.proposal, isMoney := ⟨v.proposal.late,rfl⟩,internalBasis := v.basis.internal},v.basis⟩

structure Balance where
  seller : Nat
  payer : Nat
  used : Nat
  excess : Nat
  deriving DecidableEq

def balance (b : SarbashBasis) (n : Nat) : Balance :=
  ⟨(shares debt n order b).original,(shares debt n order b).performer,
    min debt.total n,n - debt.total⟩

def posted (b : SarbashBasis) (n : Nat) (x : Balance) :=
  x.seller = (debt.settle n order).remaining.principal ∧
  x.payer = acquired b debt.principal x.seller ∧
  (debt.settle n order).remaining.total + x.used = debt.total ∧ x.used + x.excess = n

theorem postedExact (b : SarbashBasis) (n : Nat) (x : Balance) :
    posted b n x ↔ x = balance b n := by
  obtain ⟨e,f,_⟩ := moved_exact debt n order
  rw [f] at e
  rcases x with ⟨s,p,u,r⟩
  simp only [posted,balance,shares,Balance.mk.injEq]
  apply and_congr_right
  rintro rfl
  apply and_congr_right
  intro _
  omega

theorem numerical (b : SarbashBasis) (n : Nat) :
    (balance b n).seller = 3000 - n ∧ (balance b n).used = min 3000 n ∧
      (balance b n).payer = acquired b 3000 (3000-n) := by
  have e : (debt.settle n order).remaining.principal = 3000 - n := by
    have h := PerformanceCostConsistency.component_balance debt n order .principal
    change (debt.settle n order).remaining.principal = 3000 - (n - 0) at h
    exact h
  exact ⟨e,rfl,congrArg (acquired b 3000) e⟩

def account (v : Version) (r : Route) (d : Nat) (x : Balance) :=
  ∃ o, Witness paymentModel (BookPayer.entry (history v) r d) o ∧
    o.sellerPrincipal = x.seller ∧ o.acquiredPrincipal = x.payer ∧
    o.payerPosition = payerClaim (history v).payment x.payer ∧
    posted v.basis (credit r d (BookCash.target counter.cash counter.before)) x

theorem accountExact (v : Version) (r : Route) (d : Nat) (x : Balance) :
    account v r d x ↔ x = balance v.basis (credit r d (BookCash.target counter.cash counter.before)) := by
  constructor
  · rintro ⟨_,_,_,_,_,p⟩
    exact (postedExact ..).mp p
  rintro rfl
  obtain ⟨os,w⟩ := history_exists (history v) r rfl
  obtain ⟨s,p,k⟩ := buyer_balance _ _ _ _ (w d)
  rw [p] at k
  exact ⟨os d,w d,s,p,k,(postedExact ..).mpr rfl⟩

end Obligations.Audit.BookThirdRegister
