import Audit.BookProceedsPrepare
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open BookCashContractTests (j)
open BookSuretyPayment
open PersonalLiquidationConsistency (Sequence)

def snapshot (day : Nat) := Sales.calculate limited notices endDate day 4
def journal := Sales.journalFor limited notices endDate 4 [8,9]
def date : Bool → Nat
  | false => 8
  | true => 9
def statementAt (i : Bool) : Sales.Summary String String :=
  (snapshot (date i)).get (by cases i <;> rfl)

theorem readAt (i : Bool) :
    Sales.calculate limited notices endDate (date i) 4 = some (statementAt i) ∧
    Events.saleAt journal (debtOf limited) endDate (date i) =
      some (Sales.Summary.row limited (date i) (statementAt i)) ∧
    Sales.review (Sales.Summary.pool limited (statementAt i)) (statementAt i).lots
      provedIV.effective = .consistent := by
  cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem computed :
    journal = entries ∧ (statementAt false).amount = 500 ∧ (statementAt true).amount = 300 ∧
    Sales.Summary.posted limited (statementAt true) = itemized ∧
    snapshot 5 = none ∧
    Sales.calculate limited (statement 8 {lotA with proceeds := 500} :: notices) endDate 9 4 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def lateCredit := [lotA,{lotB with proceeds := 900}]
def sameInstant := [{lotA with sold := provedIV.effective},lotB]

theorem changed_right :
    Sales.review both sameInstant provedIV.effective = .simultaneous ∧
    Sales.review both lateCredit provedIV.effective = .changed ∧
    (assignedValue (Sales.atDate both lateCredit provedIV.effective) provedIV).retainedLeft = 400 ∧
    (assignedValue (Sales.splitAll both lateCredit) provedIV).retainedLeft = 200 ∧
    ¬ Composition.Witness ClaimTransferConsistency.model
      (assigned limited (Sales.atDate both lateCredit provedIV.effective) provedIV)
      (assignedValue (Sales.splitAll both lateCredit) provedIV) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rw [Sales.transfer_exact limited both lateCredit provedIV 5 endDate proved_ok]
  decide

end Obligations.Audit.BookFill.ChargeTests
