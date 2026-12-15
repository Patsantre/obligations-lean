import Audit.BookFillPriceRead
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookDeposit
variable {Party : Type} [DecidableEq Party]
variable (l : BookBank.Ledger Party) (sale : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
local notation "F" => priceBlock Party
local notation "U" => priceSource sale side damage
local notation "Z" => BookDeposit.totals sale
variable (t : BookReadings.Terms) (r : Profile)

def balancedPrice (y : (F).values) :=
  let p := (y .backing).1.principal
  let first := (y .earnest).1.paid
  let used := (y .fund).fund.used
  p.id = l.debt ∧ p.debtor = l.principal ∧ p.creditor = l.beneficiary ∧
  p.balance = l.balance ∧ p.due = l.balance ∧
  (y .backing).1.backing () = .independentTerms ∧
  first = sale.plan.paid ∧ first + used + l.balance = sale.price ∧
  used + (y .fund).fund.held = sale.plan.cash ∧
  amounts sale.contract (y .fund) = ledgerView sale ∧
  amounts sale.contract (y .fund) = some Z

theorem price_balance (link : linkedPrice l sale) (y : (F).values)
    (computed : (F).solved t r U y) : balancedPrice l sale y := by
  obtain ⟨base,solved,balance,due,id,debtor,creditor,kind⟩ := price_reading l sale side damage t r link
  rw [Block.unique _ _ _ _ (price_valid l sale side damage t r link) _ _ computed solved]
  have yes := (verify_exact ..).mp link.2.2.2.2.1
  have summaryEq := aggregate_amounts sale yes.1.2.1
  have hu : (aggregate sale).fund.used = (Z).used := by
    unfold amounts at summaryEq
    cases h : (aggregate sale).debts.lookup sale.contract <;> simp [h] at summaryEq
    exact congrArg Totals.used summaryEq
  have stock := (advance sale _ 5 0 (requested sale.plan.instructions 0) (initial sale yes.1.2.1)).2.2.1
  refine ⟨id,debtor,creditor,balance,due,kind,rfl,?_,?_,summaryEq.trans yes.2.2.2.2.1.symm,summaryEq⟩
  · change sale.plan.paid + (aggregate sale).fund.used + l.balance = sale.price
    rw [hu,← link.2.2.2.2.2]
    exact (summary sale yes.1.2.1).2.2.1
  rw [Nat.add_comm]
  exact stock

theorem no_double_credit (link : linkedPrice l sale) (y : (F).values)
    (computed : (F).solved t r U y) (extra : Nat)
    (claim : (y .earnest).1.paid + (y .fund).fund.used + extra + l.balance = sale.price) :
    extra = 0 := by
  have h := (price_balance l sale side damage t r link y computed).2.2.2.2.2.2.2.1
  omega

end Obligations.Audit.BookFill
