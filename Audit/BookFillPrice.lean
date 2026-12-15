import Audit.BookFillCombine
import Audit.BookDepositJournal
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookDeposit
variable {Party : Type} [DecidableEq Party]
variable (l : BookBank.Ledger Party) (sale : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)

inductive PriceKey where | backing | earnest | fund
  deriving DecidableEq

def priceRoot : PriceKey → Paragraph
  | .backing => ⟨.security,0⟩
  | .earnest => ⟨.security,24⟩
  | .fund => ⟨.security,26⟩

def priceBlock (P : Type) [DecidableEq P] : Block PriceKey where
  root := priceRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (priceRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .backing => ⟨String,inferInstance,P,Unit,PUnit.unit⟩
    | .earnest => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .fund => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩

local notation "F" => priceBlock Party
def distinctPrice (P : Type) [DecidableEq P] : Split (guarantee P) (priceBlock P) :=
  ⟨by intro i j; cases i <;> cases j <;> exact fun h => by cases h⟩

def securityBlock (P : Type) [DecidableEq P] := combine (guarantee P) (priceBlock P) (distinctPrice P)

def snapshot := stamp sale (5 + sale.plan.instructions.length)

def briefing : SecurityConsistency.History String Party Unit :=
  let day := (snapshot sale).day
  let paid := sale.plan.paid + (BookDeposit.totals sale).used
  let loan : Security.Installments String Party :=
    ⟨sale.contract,sale.buyer,sale.seller,day,sale.price,[⟨day,sale.price⟩],by simp,[⟨day,paid⟩]⟩
  ⟨loan,.binding,{},fun _ => ⟨sale.contract,.independentGuarantee,true,none,false,true⟩⟩

def aggregateFund : SecurityFundConsistency.Entry String Party :=
  ⟨opening sale,BookDeposit.terms sale,sale.contract,account sale,requested sale.plan.instructions 0⟩

def priceSource : (F).Source where
  cut i := if i = .earnest then stamp sale 2 else snapshot sale
  known i := if i = .earnest then stamp sale 2 else snapshot sale
  facts
    | .backing => briefing sale
    | .earnest => (assessment sale side damage).history
    | .fund => aggregateFund sale

def aggregate := step sale (opening sale) (requested sale.plan.instructions 0)

def linkedPrice :=
  sale.contract = l.debt ∧ sale.buyer = l.principal ∧ sale.seller = l.beneficiary ∧
  (snapshot sale).day ≤ l.day ∧
  verify sale [l.contract.id,l.contract.request] = some (BookDeposit.totals sale) ∧ (BookDeposit.totals sale).balance = l.balance

end Obligations.Audit.BookFill
