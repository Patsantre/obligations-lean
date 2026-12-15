import Audit.BookSalesArchive
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def lotA : Sales.Lot := ⟨1,⟨5,0⟩,300⟩
def lotB : Sales.Lot := ⟨2,⟨7,0⟩,400⟩
def statement (t : Nat) (x : Sales.Lot) : Sales.Notice String := ⟨debtOf limited,2,t,x⟩
def notices := [statement 9 lotB,statement 6 {lotA with proceeds := 200},statement 8 lotA]
def asOf (day : Nat) (xs : List (Sales.Notice String) := notices) := Sales.readLots xs (debtOf limited) 2 endDate day

theorem correct_notices :
    asOf 6 = some [{lotA with proceeds := 200}] ∧
    asOf 8 = some [lotA] ∧ asOf 9 = some [lotA,lotB] ∧
    asOf 9 notices.reverse = some [lotA,lotB] ∧
    asOf 9 (statement 8 {lotA with proceeds := 500} :: notices) = none ∧
    asOf 9 (statement 9 {lotA with sold := ⟨8,0⟩} :: notices) = some [lotB] ∧
    Sales.splitAll both [lotA,lotB] = majorSale ∧
    Sales.splitAll both [lotA,lotB,⟨3,⟨7,0⟩,1500⟩] = excessSale :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def intervening := [{later with principalClaimed := 350}]
def itemized := Sales.applyLots cappedOut both [lotA,lotB]

theorem filing_difference :
    accounts itemized 4 = both ∧ accounts itemized 6 = ⟨700,1000⟩ ∧
    accounts itemized 9 = ⟨300,1000⟩ ∧
    lo 300 (summaryOf itemized endDate 9 intervening) = 0 ∧
    hi 300 (summaryOf itemized endDate 9 intervening) = 300 ∧
    lo 300 (summaryOf (receive cappedOut 5 majorSale) endDate 9 intervening) = 300 ∧
    claims limited itemized endDate 9 intervening = .error .filingScopeUnresolved ∧
    claims limited (receive cappedOut 5 majorSale) endDate 9 intervening = .ok (result cappedOut.file 300) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookFill.ChargeTests
