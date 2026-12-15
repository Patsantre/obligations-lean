import Audit.BookOrderCompactRefundDossiers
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

variable (files : J → Dossier P B) (identify : Source files → String)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J]

theorem paidBelow {bill : BookDeposit.Ledger P} (w : GroupFile bill) :
    bill.plan.paid < bill.price := by
  have h := w.group.positive
  simp only [BookDeposit.totals] at h
  omega

def consistentPrice (x : Source files) (a : State) :=
  let r := (files x.1).req x.2
  let key := billKey files identify x
  r.exchange.full = decide (amount a key ⟨r.second.cut.day,1⟩
      (partOf r.exchange.receipt (already (w := r.group))) = BookCoDebtors.remaining r.group.group) ∧
  viaHistory key r.exchange a = r.exchange.paid ∧
  r.second.plan.paid < r.second.price ∧
    (allocation key r.exchange r.exchange.order.asOf).part.hi ≤ r.second.price ∧
    viaHistory key r.exchange a + r.exchange.balance = r.second.price ∧
    ∀ t profile,
      (∃ y, Block.solved t profile (exchangeBlock P) (exchangeSource r.exchange) y) ∧
      ∀ y, Block.solved t profile (exchangeBlock P) (exchangeSource r.exchange) y →
        exchangeReading r.exchange profile y ∧
        ∀ n, y .reciprocal n ↔ 0 < n ∧ viaHistory key r.exchange a + n ≤ r.second.price

theorem final105 (js : List J) (qs : List Q) (es : List R)
    (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ r, r ∈ es) :
    verify files identify watch eqs js qs es = true ↔
      sound (returns files identify js) ∧ ∃ vs : J → List (Voucher P),
        (∀ j, realizations (files j) (vs j)) ∧
        (∃ a, pinned (returns files identify js) watch (point files identify) vs a ∧
          ∀ x, consistentPrice files identify x a) ∧
        ∀ r, check (eqs r) (fun j => answer (vs j)) = true := by
  rw [verify105 _ _ _ _ _ _ _ cj cq ce]
  constructor
  · rintro ⟨ok,vs,k,⟨a,h⟩,g⟩
    refine ⟨ok,vs,k,⟨a,h,?_⟩,g⟩
    intro x
    let r := (files x.1).req x.2
    let key := billKey files identify x
    have stamp : states (allocation key r.exchange r.exchange.order.asOf) a := h.2 (x,true)
    have same := pricePaid key r.exchange a stamp
    have strict := paidBelow r.group
    have bound := Nat.le_of_lt strict
    have cut := depositAmount r.exchange.receipt key (already (w := r.group))
      r.second.cut.day a (h.2 (x,false))
    refine ⟨?_,same,strict,priceLimit key r.exchange bound,?_,?_⟩
    · exact congrArg (fun n => decide (n = BookCoDebtors.remaining r.group.group)) cut.symm
    · exact (congrArg (· + r.exchange.balance) same).trans (r.exchange.total bound)
    intro t profile
    exact ⟨Block.exists_solution _ _ _ _ (exchange_valid r.exchange t profile),
      fun y solved => ⟨exchange_read r.exchange t profile y bound solved,
        reciprocal key r.exchange t profile y bound solved a stamp⟩⟩
  rintro ⟨ok,vs,k,⟨a,h,_⟩,g⟩
  exact ⟨ok,vs,k,⟨a,h⟩,g⟩

end Refunds
end History
end Obligations.Audit.FiniteConsistency
