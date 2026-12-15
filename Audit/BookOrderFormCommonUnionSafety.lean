import Audit.BookOrderFormCommonUnionSales
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
variable (ar : Archive P) (early : Early) (x : Loaded P B)

def summaryRow := rowAt x.packet.p x.packet.day x.packet.transfer (timing x.packet early) x.summary

structure Includes (base added : Archive P) : Prop where
  payments : ∀ v ∈ base.journal.payments, v ∈ added.journal.payments
  sales : ∀ v ∈ base.journal.sales, v ∈ added.journal.sales
  banks : ∀ v ∈ base.banks, v ∈ added.banks
  courts : ∀ v ∈ base.courts, v ∈ added.courts
  amounts : ∀ v ∈ base.amounts, v ∈ added.amounts

structure Safe : Prop where
  payments : ∀ v ∈ ar.journal.payments, debtOf v = debtOf x.packet.p ∧
    v.suretyPayment.day = x.packet.p.suretyPayment.day → v = x.packet.p
  sales : compatibleSales (debtOf x.packet.p) x.packet.cut x.packet.day
    (summaryRow early x) ar.journal.sales
  banks : ∀ v ∈ ar.banks, bankId v = bankId (Events.raw x.packet.bank) → v = Events.raw x.packet.bank
  courts : ∀ v ∈ ar.courts, courtId v = courtId x.packet.q → v = x.packet.q
  amounts : ∀ n, x.packet.difference = some n →
    ∀ m, (bankId (Events.raw x.packet.bank),m) ∈ ar.amounts → m = n

theorem amount_mem (k : BankId P) (n : Int) (ts : Sheet P) :
    n ∈ values k ts ↔ (k,n) ∈ ts := by
  induction ts with
  | nil => simp [values,List.filterMap]
  | cons pair tail ih =>
    rcases pair with ⟨j,m⟩
    unfold values at *
    by_cases e : j = k
    · subst j; simp [List.filterMap,ih]
    simp [List.filterMap,e,Ne.symm e,ih]

theorem necessary (h : Backs x.packet (timing x.packet early) x.summary ar)
    (base : Archive P) (inc : Includes base ar) : Safe base early x := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v m e
    exact (selected _ _ _ h.paymentIn).2.2 v (inc.payments _ m) (decide_eq_true e)
  · intro v m
    exact (winner _ _ _ _ _ h.saleIn).2.2 v (inc.sales _ m)
  · intro v m e
    exact (selected _ _ _ h.bankIn).2.2 v (inc.banks _ m) (decide_eq_true e)
  · intro v m e
    exact (selected _ _ _ h.courtIn).2.2 v (inc.courts _ m) (decide_eq_true e)
  intro n e m j
  have t := (amount_mem _ _ _).mpr (inc.amounts _ j)
  have eq : values (bankId (Events.raw x.packet.bank)) ar.amounts = [n] :=
    (singled ..).mp (h.amountIn n e)
  rw [eq] at t
  simpa using t

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
