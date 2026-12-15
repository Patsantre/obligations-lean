import Audit.BookFillWorkJoint
import Audit.BookOmission
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookLodging
variable {P : Type} [DecidableEq P] {bill : BookDeposit.Ledger P} {w : GroupFile bill}

structure ExchangeCase (w : GroupFile bill) where
  order : Instruction w.venue
  receipt : Cash w.venue bill.cut.day
  lodged : BookLodging.ready w.pool order receipt
  clause : BookOmission.Clause
  positive : 0 < bill.price

variable (e : ExchangeCase w)

def ExchangeCase.full := decide (e.receipt.credited bill.cut.day = BookCoDebtors.remaining w.group)
def ExchangeCase.balance := BookLodging.due e.order e.receipt (BookCoDebtors.remaining w.group)
def ExchangeCase.paid := bill.plan.paid + (BookDeposit.totals bill).used +
  BookCoDebtors.credited w.group + e.receipt.credited e.order.asOf

structure Continuation (job : WorkCase P) : Prop where
  buyer : job.file.buyer = bill.buyer
  seller : job.file.seller = bill.seller
  date : job.file.formed = e.order.asOf
  sum : job.file.amount = e.balance

inductive ExchangeKey where | notice | condition | reciprocal
  deriving DecidableEq

def exchangeRoot : ExchangeKey → Paragraph
  | .notice => ⟨.performance,3⟩
  | .condition => ⟨.performance,24⟩
  | .reciprocal => ⟨.performance,25⟩

def exchangeBlock (P : Type) : Block ExchangeKey where
  root := exchangeRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (exchangeRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .notice => ⟨P,Unit,PUnit.unit⟩
    | .condition => PUnit.unit
    | .reciprocal => ⟨P,SaleAct Unit,PUnit.unit⟩

local notation "D" => e.order.asOf
local notation "F" => e.full
def exchangeSource : (exchangeBlock P).Source where
  cut _ := ⟨D,0⟩
  known _ := ⟨D,0⟩
  facts
    | .notice => (BookOmission.check bill e.clause F D sarbash).history
    | .condition => (BookOmission.assessment bill e.clause F D).history
    | .reciprocal => (BookExchange.assessment bill e.positive e.paid D).history

theorem ExchangeCase.mature : bill.cut.day ≤ e.order.asOf :=
  Nat.le_trans e.receipt.ordered e.lodged.2.2.2

theorem ExchangeCase.posted : post w.pool e.order = some e.balance :=
  (post_exact ..).mpr ⟨e.receipt,(deposit_exact ..).mpr ⟨e.lodged,rfl⟩⟩

end Obligations.Audit.BookFill
