import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimantsTests
import Audit.BookCashExchangeTests
import Audit.BookCashElectionTests
import Audit.BookCashWorkTests
import Audit.BookCashRemedies

namespace Obligations.Audit.BookCashRemediesTests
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
theorem intervals (b : Bool) : BookWork.delayFacts file "другая" hearing b := by
  cases b <;> exact ⟨by decide,⟨by decide,by change 8 < 12; decide⟩,rfl,rfl,rfl⟩

theorem delayed (b : Bool) : BookWork.delayLaw file "другая" hearing b (!b) := by
  apply (BookWork.delay_exact _ _ _ _ _).mpr
  exact ⟨intervals b,rfl⟩

def quote : BookWork.Quote file := ⟨"новый подрядчик",⟨by decide,by decide⟩,18,15,4,by decide,true⟩

theorem combined (blocked : Bool) (q : BookWork.Quote file) :
    remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) blocked q (!blocked) (BookWork.expense file q) := by
  apply (remedies_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) blocked q _ _).mpr
  exact ⟨BookCashWorkTests.combined _,rfl,intervals blocked,rfl,rfl⟩

example : remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 := combined _ _
example : remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) false quote true 11 := combined _ _
example : remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) false {quote with incurred := false} true 0 := combined _ _
example : remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true {quote with ceiling := 2} false 0 := combined _ _

theorem no_double (b : Bool) (answer : Bool) (cost : Nat)
    (yes : remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) b quote answer cost) :
    answer = !b ∧ cost = 11 :=
  ((remedies_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) b quote _ _).mp yes).2.2.2

example : ¬ remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote true 11 := by
  intro wrong
  cases (no_double _ _ _ wrong).1

example : ¬ remediesLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) false quote true 20 := by
  intro wrong
  cases (no_double _ _ _ wrong).2

end Obligations.Audit.BookCashRemediesTests
