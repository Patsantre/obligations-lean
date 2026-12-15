import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtors

namespace Obligations.Audit.BookCashCoDebtorsTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing)
open BookCashCloseTests (sample)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)
open IndependentGuarantee BookBank BookCashBankTests

open BookCashDepositTests (testPlan account)
open BookCoDebtors PluralObligation

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def partialPlan := {testPlan with cash := 20}
def result : BookDeposit.Totals := ⟨20,0,50,50⟩
theorem prior : depositLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result := by
  obtain ⟨run,checks⟩ := BookCashBankRunTests.confirmed _ _ BookCashBankTests.case0
  exact (deposit_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result admitted separate ready).mpr ⟨run,checks,rfl⟩

def pair : Parties String 2 :=
  ⟨by decide,fun i => if i = 0 then "Д" else "содолжник",by decide,"К",by decide⟩

def extension (grounds : Grounds) (amount : Nat) : Extension (account partialPlan) result 2 :=
  ⟨by decide,pair,0,rfl,rfl,Division.equal 2 25,grounds,1,amount,
    fun i => ⟨True,i = 0,i = 0⟩,False⟩

def solid : Grounds := {solidarityByLawOrContract := true}

theorem combined (grounds : Grounds) (amount : Nat) :
    groupLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result (extension grounds amount)
      (remaining (extension grounds amount)) :=
  (group_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result _ _).mpr ⟨prior,rfl⟩

example : remaining (extension {} 70) = 25 := by rfl
example : remaining (extension solid 70) = 0 := by rfl
example : remaining (extension solid 40) = 10 := by rfl
example : remaining (extension {connectedWithBusiness := true} 40) = 10 := by rfl
example : remaining (extension {connectedWithBusiness := true,businessPresumptionDisplaced := true} 40) = 25 := by rfl

theorem internal_only : recourseLaw (extension solid 70) 0 := by
  have branch : solidLaw (extension solid 70) 0 := (combined solid 70).2.1
  obtain ⟨_,_,_,_,_,settle⟩ := branch
  exact settle rfl

theorem personal :
    ∃ w, Consistency.Composition.Witness PluralConsistency.solidary (solidAt (extension solid 40) 2) w ∧
      ¬ w.passes 0 10 ∧ w.passes 1 10 ∧ ¬ w.passes 1 11 := by
  have branch : solidLaw (extension solid 40) 10 := (combined solid 40).2.1
  obtain ⟨_,w,valid,_,checks,_⟩ := branch
  refine ⟨w,valid,?_⟩
  rw [checks,checks,checks]
  simp [extension]

example : plenum54 (extension solid 40) 0 4 =
    some ⟨"Д","содолжник",.perform 11⟩ := by rfl
example : plenum54 (extension solid 40) 0 15 = none := by rfl

end Obligations.Audit.BookCashCoDebtorsTests
