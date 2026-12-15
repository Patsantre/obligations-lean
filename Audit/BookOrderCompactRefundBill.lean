import Audit.BookOrderCompactRefundOrigins
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Refunds

structure Stamp where
  debt : DebtId
  time : Moment
  part : Portion
  value : Bool

def states (s : Stamp) (a : State) :=
  ∀ i, s.part.lo ≤ i → i < s.part.hi → (a s.debt s.time i ↔ s.value = true)

theorem states_amount (s : Stamp) (a : State) (ok : states s a) :
    amount a s.debt s.time s.part = if s.value then s.part.hi - s.part.lo else 0 := by
  rw [amount_uniform _ _ _ _ (s.value = true) ok]
  cases s.value <;> simp

open SubstitutePerformance
variable {v : Deposit.Venue} {day : Nat} (cash : BookLodging.Cash v day)
  (d : DebtId) (lo : Nat)


def atDay (n : Nat) : Stamp :=
  ⟨d,⟨n,1⟩,partOf cash lo,cash.outcome.creditVisible n⟩

theorem depositAgrees (n : Nat) : states (atDay cash d lo n) (depositState cash d lo) := by
  intro i l u
  exact ⟨fun h => (creditDay cash n).mp h.2.2.2,fun h => ⟨rfl,l,u,(creditDay cash n).mpr h⟩⟩

theorem depositAmount (n : Nat) (a : State) (ok : states (atDay cash d lo n) a) :
    amount a d ⟨n,1⟩ (partOf cash lo) = cash.credited n := by
  rw [← cashAmount cash d lo n]
  exact (states_amount _ _ ok).trans (states_amount _ _ (depositAgrees cash d lo n)).symm

variable {bill : BookDeposit.Ledger P} {w : GroupFile bill} (e : ExchangeCase w)

def already := bill.plan.paid + (BookDeposit.totals bill).used + BookCoDebtors.credited w.group
def allocation (n : Nat) := atDay e.receipt d (already (w := w)) n

theorem priceLimit (bound : bill.plan.paid ≤ bill.price) :
    (allocation d e e.order.asOf).part.hi ≤ bill.price := by
  have t := e.total bound
  obtain ⟨_,_,_,_,bal,_⟩ := (BookLodging.deposit_exact w.pool e.order e.receipt e.balance).mpr
    ⟨e.lodged,rfl⟩
  have cap := BookLodging.limits w.pool e.order e.receipt e.lodged
  unfold ExchangeCase.paid at t
  change already (w := w) + e.receipt.principal ≤ bill.price
  unfold already
  omega

noncomputable def viaHistory (a : State) :=
  already (w := w) + amount a d ⟨e.order.asOf,1⟩ (partOf e.receipt (already (w := w)))

theorem pricePaid (a : State) (ok : states (allocation d e e.order.asOf) a) :
    viaHistory d e a = e.paid := by
  rw [viaHistory,depositAmount _ _ _ _ a ok]
  rfl

theorem reciprocal (t : BookReadings.Terms) (r : BookReadings.Profile)
    (y : (exchangeBlock P).values) (bound : bill.plan.paid ≤ bill.price)
    (solved : Block.solved t r (exchangeBlock P) (exchangeSource e) y)
    (a : State) (ok : states (allocation d e e.order.asOf) a) (n : Nat) :
    y .reciprocal n ↔ 0 < n ∧ viaHistory d e a + n ≤ bill.price := by
  rw [(exchange_read e t r y bound solved).1,pricePaid d e a ok]
  have := e.total bound
  omega

end Refunds
end History
end Obligations.Audit.FiniteConsistency
