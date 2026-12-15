import Audit.BookCashBankRunTests
import Audit.BookCashDeposit

namespace Obligations.Audit.BookCashDepositTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing)
open BookCashCloseTests (sample)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)
open IndependentGuarantee BookBank BookCashBankTests

def testPlan : BookDeposit.Plan :=
  ⟨"взнос","отдельный фонд","обеспечение",30,90,
    {writing := some (⟨4,0⟩,.earnest)},[("один",40),("два",70)]⟩

def post := postDeposit d cash days (reg 300) sale (contest 300) base request h capped closing indexed
def account := priceLedger d days

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem combined : depositLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 testPlan ⟨70,20,0,0⟩ := by
  obtain ⟨run,checks⟩ := BookCashBankRunTests.confirmed _ _ BookCashBankTests.case0
  exact (deposit_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 testPlan ⟨70,20,0,0⟩ admitted separate ready).mpr ⟨run,checks,rfl⟩

example : (BookDeposit.closingView (account testPlan)).map
    (fun s => (s.closed,s.fund.held,s.fund.toReturn,s.fund.returned)) =
    some (true,0,20,0) := by rfl

example : post {testPlan with cash := 20} = some ⟨20,0,50,50⟩ := by rfl
example : post {testPlan with instructions := []} = some ⟨0,90,70,70⟩ := by rfl
example : post {testPlan with paid := 100} = some ⟨0,90,0,0⟩ := by rfl
example : post {testPlan with paid := 101} = none := by rfl
example : post {testPlan with fundId := "взнос"} = none := by rfl
example : post {testPlan with instructions := [("один",40),("один",40)]} = none := by rfl
example : post {testPlan with clauseId := "наличные"} = none := by rfl
example : post {testPlan with clauseId := "платёж"} = none := by rfl
example : post {testPlan with clauseId := "зачёт"} = none := by rfl
example : post {testPlan with clauseId := "поручитель уплатил"} = none := by rfl
example : post {testPlan with clauseId := "будущий"} = none := by rfl
example : post {testPlan with clauseId := "г"} = none := by rfl

def uncertain := {testPlan with evidence := {writing := some (⟨4,0⟩,.unclear)}}
example : (BookDeposit.qualification (account uncertain)).kind = .advance := by rfl
example : post uncertain = some ⟨70,20,0,0⟩ := by rfl
example : BookDeposit.failure (account uncertain) true 50 = none := by rfl
example : BookDeposit.failure (account testPlan) true 50 = some (⟨30,0,0⟩,20) := by rfl
example : BookDeposit.failure (account testPlan) false 50 = some (⟨0,30,30⟩,20) := by rfl

end Obligations.Audit.BookCashDepositTests
