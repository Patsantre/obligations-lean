import Audit.BookCashBankTests
import Audit.BookCashBankRun

namespace Obligations.Audit.BookCashBankRunTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing)
open BookCashCloseTests (sample)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)
open IndependentGuarantee BookBank BookCashBankTests

def run (mode : AssignedSetoff.Reading) (bank : BookBank.Contract String) :=
  runBank d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request mode h capped closing bank rates

def record (mode : AssignedSetoff.Reading) (bank : BookBank.Contract String) :=
  (run mode bank).map fun result =>
    let l := bankLedger cash sale h bank result.1
    (l.balance,charged l,credit l,residual l,reimburse l,borne l,result.2.interest)

theorem confirmed (bank : BookBank.Contract String) (v : GuarantorLiability.Award String String)
    (yes : BookCashBankTests.joint bank v) :
    run .sarbash2016 bank = some (sample,v) ∧ bankChecks cash sale h j bank sample v :=
  (bank_certified d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing bank rates sample v
    admitted separate ready).mp yes

theorem computed :
    run .sarbash2016 indexed = some (sample,award0) ∧
    run .sarbash2016 fixedAmount = some (sample,award1) ∧
    run .sarbash2016 over = some (sample,award2) :=
  ⟨(confirmed _ _ case0).1,(confirmed _ _ case1).1,(confirmed _ _ case2).1⟩

theorem zero_limit :
    run .sarbash2016 {indexed with ceiling := 0} = none := by
  let bank := {indexed with ceiling := 0}
  change runBank d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped closing bank rates = none
  unfold runBank
  rw [show runClosing d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped closing = some sample from
      BookCashCloseTests.computed]
  rfl

end Obligations.Audit.BookCashBankRunTests
