import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimantsTests
import Audit.BookCashExchangeTests
import Audit.BookCashElection

namespace Obligations.Audit.BookCashElectionTests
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

open BookElection (File Offer)
def file : File String := ⟨"Д","К",10,by decide,"ремонт",5,6,7,by decide,by decide⟩
def hearing : BookElection.Hearing file :=
  ⟨8,by decide,⟨True,False,False⟩,fun _ => False,True,
    .fulfilled ⟨12,true⟩,by intro e h; cases h; exact ⟨by decide,rfl⟩⟩
def award : PerformanceInKind.CourtRecord (BookElection.hearing file hearing) :=
  .periodicAward
    ⟨⟨⟨by decide,by change 8 < 12; decide⟩,fun ⟨_,bad⟩ => bad⟩,
      ⟨trivial,fun h => h.1⟩⟩ trivial 9 (by decide) 3 (by decide)

def offered : Offer file :=
  ⟨true,⟨.perform (.work "ремонт"),8,none,by simp⟩,by decide⟩
def completed : Offer file :=
  ⟨true,⟨.perform (.work "ремонт"),8,some 12,by simp⟩,by decide⟩
def wrong : Offer file :=
  ⟨true,⟨.perform (.work "доставка"),8,some 12,by simp⟩,by decide⟩

theorem combined (offer : Offer file) (day : Nat) (after : 8 ≤ day) :
    electionLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award day offer
      (3 * (min day 12 - 9)) :=
  (election_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award day offer _).mpr
    ⟨BookCashExchangeTests.afterRefund,⟨rfl,rfl,by decide,after⟩,rfl⟩

example : BookElection.balance file offered 14 = 10 := by rfl
example : BookElection.balance file completed 11 = 10 := by rfl
example : BookElection.balance file completed 12 = 0 := by rfl
example : BookElection.balance file wrong 14 = 10 := by rfl
example : BookElection.balance file {completed with allowedLate := false} 14 = 10 := by rfl
example : BookElection.accrued file hearing award 10 = 3 := by rfl
example : BookElection.accrued file hearing award 12 = 9 := by rfl
example : BookElection.accrued file hearing award 100 = 9 := by rfl

theorem no_extra (penalty : Nat)
    (yes : electionLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed penalty) :
    penalty = 9 := (election_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed penalty).mp yes |>.2.2

theorem no_second_choice :
    ¬ ChoiceOfPerformance.Fixes (BookElection.options file)
      (.fixed (BookElection.pair file).substitute) .creditorDemands (.fixed (BookElection.pair file).main) :=
  (((combined completed 14 (by decide)).2.2.2.2.1.1.2) _ _).2

end Obligations.Audit.BookCashElectionTests
