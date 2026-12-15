import Audit.BookOrderMixedJoint
import Audit.PaymentSetoffHistory
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PaymentAllocation PaymentSetoffHistory

structure Offset where
  payment : Lot
  delivered : Moment
  document : String
  debts : Amounts
  counter : Nat
  limit : Nat
  allocation : PaymentAllocation.Order

namespace Offset
variable (d : Offset)
def notice := extra d.delivered 0 (digits d.document.data)
def paid := extra d.payment.sold 1 d.payment.id
def comparisonKey : Edge := (d.notice,d.paid)

theorem distinct : d.notice ≠ d.paid := by simp [notice,paid,extra_inj]

theorem payment_exact (e : Offset) :
    d.paid = e.paid ↔ d.payment.sold = e.payment.sold ∧ d.payment.id = e.payment.id := by
  simp [paid,extra_inj]

theorem document_exact (e : Offset) :
    d.notice = e.notice ↔ d.delivered = e.delivered ∧ d.document = e.document := by
  rw [notice,notice,extra_inj]
  simp only [true_and]
  apply and_congr_right
  intro _
  constructor
  · intro eq
    exact congrArg String.mk (digits_inj _ _ eq)
  intro h
  rw [h]

def result (r : Relation) :=
  bookAmounts d.debts d.counter d.limit d.payment.proceeds d.allocation (r d.comparisonKey)

def observe (accept : PaymentSetoffHistory.Balances → Bool) : Constraint where
  reads := [d.comparisonKey]
  run := fun r => match d.result r with
    | .error _ => false
    | .ok b => accept b
  stable := by
    intro f g h
    have e : d.result f = d.result g := by unfold result; rw [h _ (.head _)]
    simp only [e]

def accounted (b : PaymentSetoffHistory.Balances) :=
  b.firstDebt + b.secondDebt + (d.payment.proceeds - b.unapplied) + b.applied = d.debts.total ∧
    b.counterDebt + b.applied = d.counter ∧ b.applied ≤ d.limit ∧ b.unapplied ≤ d.payment.proceeds

theorem observe_exact (accept : PaymentSetoffHistory.Balances → Bool) (r : Relation) :
    (d.observe accept).run r = true ↔
      ∃ b, d.result r = .ok b ∧ accept b = true ∧ d.accounted b := by
  constructor
  · intro h
    cases e : d.result r with
    | error err => simp [observe,e] at h
    | ok b =>
      exact ⟨b,rfl,by simpa [observe,e] using h,no_double_count _ _ _ _ _ _ b e⟩
  rintro ⟨b,e,h,_⟩
  simp [observe,e,h]

theorem calendar (r : Relation) (ok : chronological r) (diff : d.delivered ≠ d.payment.sold) :
    d.result r = bookAmounts d.debts d.counter d.limit d.payment.proceeds d.allocation
      (d.delivered.before d.payment.sold) := by
  unfold result
  rw [fixed ok d.comparisonKey (.inl diff)]
  rfl
end Offset

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
