import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimantsTests
import Audit.BookCashExchangeTests
import Audit.BookCashElectionTests
import Audit.BookCashWorkTests
import Audit.BookCashRemediesTests
import Audit.BookCashCollectionTests
import Audit.BookCashExit

namespace Obligations.Audit.BookCashExitTests
open BookCash BookCashTests BookCashRaceTests BookCashEstateTests BookCashBondTests
open BookCashClosingTests (base closing)
open BookCashCloseTests (sample)
open BookCashSaleTests (sale)
open BookCashContractTests (j ready)
open BookCashOffsetTests (request)
open IndependentGuarantee BookBank BookCashBankTests

open BookCashCoDebtorsTests (partialPlan result extension solid prior)
open Deposit BookLodging
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookCashClaimantsTests (pool debtors held refund lodged)


open BookCashElectionTests (file hearing award completed)
open BookWork (evidence)

open BookCashWorkTests (incident issuer proof)

open BookCashRemediesTests (quote)

open BookCashCollectionTests (flow)
open BookExit
def account : Account String := ⟨⟨"другая","ремонт","Д","К"⟩,13,5,2,by decide,by decide⟩
def consent (yes : Bool) := ClaimTransfer.Statutory.Evidence.decided yes (t account 2)

theorem accord (r : AccordDischargeConsistency.Reading) (part : Bool) :
    BookExit.check account r part := by
  cases r <;> cases part <;> exact ⟨rfl,rfl⟩

theorem release (objected intact : Bool) : releaseCheck account objected intact := by
  cases objected <;> cases intact <;> exact ⟨rfl,rfl,rfl⟩

def newBook (yes : Bool) :=
  ((deed account "дополнительный" (consent yes)).apply (base account)
    (t account 4) (t account 6)).toOption.get (by cases yes <;> rfl)

theorem replace (yes : Bool) :
    changed account "дополнительный" (consent yes) (newBook yes) := by
  cases yes <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem combined (part objected intact yes : Bool) :
    exitLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes := by
  apply (exit_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes) _ _ _).mpr
  exact ⟨BookCashCollectionTests.combined,accord .sarbash part,release objected intact,
    ⟨newBook yes,replace yes⟩,by cases yes <;> rfl,rfl,by cases objected <;> cases intact <;> rfl⟩

example : (deed account "дополнительный" .pending).continues
    (instrument account "дополнительный") (t account 6) = .error (.factNeeded "обеспечение") := by rfl
example : (deed account "дополнительный" (.decided true (t account 7))).continues
    (instrument account "дополнительный") (t account 6) = .error (.factNeeded "обеспечение") := by rfl

example : observe account .sarbash true .beforeReceipt = .ok (5,⟨5,⟨5,5⟩⟩) := by rfl
example : observe account .deferred true .beforeReceipt = .ok (5,⟨5,⟨2,2⟩⟩) := by rfl
example : replay account true true = .ok (.objected,none,5) := by rfl
example : replay account false true = .ok (.confirmed,some ⟨15,0⟩,2) := by rfl

theorem linked (part objected intact yes : Bool) :
    titleExit d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes := by
  apply (BookCash.title_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes) _ _ _).mpr
  exact ⟨combined _ _ _ _,by decide,by decide,⟨_,rfl,rfl,rfl,rfl⟩,
    ⟨_,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl,rfl,rfl⟩⟩

end Obligations.Audit.BookCashExitTests
