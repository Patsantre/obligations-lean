import Audit.BookCashClosing
import Audit.BookCashBondTests

namespace Obligations.Audit.BookCashClosingTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request primary reduced)
open DebtAssumption

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def base := {u with journal := u.journal.take 1}
def closing : Closing := ⟨"после замены",⟨6,1⟩,150,"поручитель уплатил",⟨6,3⟩,60⟩
def first : Proposal String :=
  let pair := (runShift d cash a (reg 300) sale (reduced primary) base).toOption.get (by rfl)
  ⟨true,.protectedThirdParty,report,totals 300,primary,pair.1,pair.2⟩

def estate (plan : Shift String String) (t : Proposal String) :=
  (estateBalance d cash a (reg 300) sale (afterOffset t.totals t.posting) plan t.state h).toOption
def finalAccount := (estate paidPlan paid).get (by rfl)

theorem signed_first :
    solveBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h signedBond = some (first,.incoming,600) :=
  reached base .sarbash2016 primary signedBond first.state first.decision .incoming 600
    (by decide) rfl (by decide) rfl rfl (by decide) rfl

theorem combined :
    closedBond d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h paid capped j refusalCase
      .incoming 290 finalAccount closing first original 350 350 := by
  apply (closing_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h paid capped j refusalCase
    .incoming 290 finalAccount closing first original 350 350 admitted separate ready
    ⟨rfl,rfl,by decide,rfl,rfl,rfl,rfl,by decide,Or.inl rfl⟩).mpr
  exact ⟨⟨reached base .sarbash2016 primary capped first.state first.decision .incoming 350
    (by decide) rfl (by decide) rfl rfl (by decide) rfl,
    reached u .sarbash2016 primary capped original.state original.decision .incoming 350
      (by decide) rfl (by decide) rfl rfl (by decide) rfl,payment_case.1⟩,rfl,by decide,rfl⟩

example : finalAccount.afterPayments = 290 ∧ finalAccount.recoverable = some 250 ∧
    (dualBalance cash paidPlan paid capped finalAccount).distribute 320 =
      .ok ⟨290,30,0,⟨0,30⟩⟩ ∧
    (dualBalance cash paidPlan paid capped finalAccount).distribute 400 =
      .ok ⟨290,60,50,⟨0,0⟩⟩ := ⟨rfl,rfl,rfl,rfl⟩

def large := {closing with sent := 650}
def excessPlan := finalPlan cash sale base signedBond large
def excessResult : Proposal String :=
  let pair := (runShift d cash a (reg 300) sale (reduced primary) excessPlan).toOption.get (by rfl)
  ⟨true,.protectedThirdParty,report,totals 300,primary,pair.1,pair.2⟩

theorem overpaid :
    threeReads d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h excessResult signedBond .ended 0
      large first original 600 450 ∧
    repeatLaw cash sale base excessResult signedBond large first 600 450 ∧
    excessResult.state.excess = 200 ∧ (Surety.splitPayment large.sent 600 450).repeated = 150 ∧
    dischargedByBond cash excessPlan excessResult signedBond = 450 := by
  have facts : closingFacts cash sale base excessResult signedBond large first original 600 450 :=
    ⟨rfl,rfl,by decide,rfl,rfl,rfl,rfl,by decide,Or.inr rfl⟩
  exact ⟨⟨signed_first,BookCashBondTests.primary_case,
    reached excessPlan .sarbash2016 primary signedBond excessResult.state excessResult.decision .ended 0
      (by decide) rfl (by decide) rfl rfl (by decide) rfl⟩,
    repeat_read cash sale base excessResult signedBond large first original 600 450 facts,rfl,rfl,rfl⟩

end Obligations.Audit.BookCashClosingTests
