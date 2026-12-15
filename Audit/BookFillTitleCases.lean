import Audit.BookFillTitleGroup
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy
open ClaimTransfer Formality

def instrumentIV : Reference String String := ⟨"поставка","уступка","П","Ц",none⟩
def registerIV : RegistryEntry String String := ⟨instrumentIV,"реестр",.registered,⟨5,3⟩⟩
def formIV : FileFacts String String :=
  {source := "поставка",originalForm := some .written,originalRegistry := some "реестр",
   agreed := ⟨1,0⟩,completeThrough := endDate,instruments := [⟨instrumentIV,⟨1,0⟩,⟨1,0⟩,.paper true⟩]}

def caseIV : DealFacts String String :=
  ⟨true,none,formIV,"реестр",⟨"Ф","поставка","поставка",⟨5,4⟩,.neitherKnewNorShouldKnow⟩,
    ⟨5,2⟩,"платёж цеденту",100,"повторная уступка",⟨6,2⟩,150,
    [⟨"поставка","уступка","П",.knew,⟨5,1⟩,⟨6,3⟩⟩]⟩
def enteredIV := {caseIV with form := {formIV with entries := [registerIV]}}

def paidIV : Collection String String splitSale :=
  ((titleFile limited splitSale provedIV endDate caseIV).atTime caseIV.received).toOption.get (by rfl)

theorem basicIV : TitleOK limited splitSale provedIV endDate caseIV paidIV := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,(by intro t h; cases h),by decide,by decide,rfl,rfl,rfl,by decide,?_,by rfl,?_⟩
  · refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
    intro e mem
    cases mem
  apply AssignmentRiskConsistency.admissible_of_result _ _ _ _ (by rfl)

theorem registeredIV : TitleOK limited splitSale provedIV endDate enteredIV paidIV := by
  refine {basicIV with registration := ?_}
  refine ⟨rfl,rfl,rfl,by decide,by decide,by decide,rfl,?_,_,_,by rfl,by rfl,by rfl⟩
  intro e mem _
  change e ∈ [registerIV] at mem
  simp at mem
  subst e
  rfl

theorem matching : sameDocument limited splitSale provedIV endDate caseIV ∧
    sameDocument limited splitSale provedIV endDate enteredIV := ⟨by rfl,by rfl⟩

end Obligations.Audit.BookFill.ChargeTests
