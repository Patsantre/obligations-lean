import Audit.BookFillTitleCases
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy
open ClaimTransfer Formality

def observed (g : DealFacts String String) :=
  titleLedger limited splitSale provedIV 5 endDate g paidIV

theorem transfer_tests :
    observed caseIV .ban = true ∧
    observed caseIV .time = .identified .futureAcquisition ⟨5,1⟩ ∧
    observed caseIV .form = .ok .protectedThirdParty ∧
    observed enteredIV .form = .ok .registered ∧
    observed caseIV .money = .ok ⟨100,100,0⟩ ∧
    observed caseIV .risk = .ok (some ⟨⟨"уступка","Ц",⟨5,1⟩,600⟩,"Ф",150,true,false⟩) :=
  ⟨by rfl,by rfl,by rfl,by rfl,by rfl,by rfl⟩

theorem partial_account :
    paidIV.holderBalance = 500 ∧ paidIV.retained = 200 ∧ paidIV.discharged = 100 ∧
    paidIV.holderBalance + paidIV.retained + paidIV.discharged + splitSale.toSurety = 1000 :=
  ⟨by rfl,by rfl,by rfl,by rfl⟩

end Obligations.Audit.BookFill.ChargeTests
