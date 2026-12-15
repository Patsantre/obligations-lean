import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimantsTests
import Audit.BookCashExchangeTests
import Audit.BookCashElectionTests
import Audit.BookCashWorkTests
import Audit.BookCashRemediesTests
import Audit.BookCashCollection

namespace Obligations.Audit.BookCashCollectionTests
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
open BookWork (Flow)
def flow (response : Nat) : Flow file 11 :=
  ⟨"старший",⟨by decide,by decide⟩,8,"дополнительный",⟨by decide,by decide⟩,
   6,by decide,5,by decide,by decide,[(⟨11,0⟩,2),(⟨12,0⟩,1),(⟨14,0⟩,2)],4,response⟩

theorem ok : BookWork.supported file hearing (flow 4) 4 := by
  refine ⟨⟨rfl,rfl,?_,by decide⟩,⟨rfl,rfl,rfl,rfl,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩,rfl⟩
  · simp [BookWork.allocation,flow,BookWork.stamp,BookCashElectionTests.hearing,Surety.Moment.before]
  · intro f bad; cases bad <;> contradiction

theorem combined : collectionLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 :=
  (collection_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4).mpr
    ⟨BookCashRemediesTests.combined _ _,ok,rfl,rfl⟩

theorem beforeDeadline : collectionLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 5) 0 5 0 := by
  apply (collection_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 5) 0 5 0).mpr
  refine ⟨BookCashRemediesTests.combined _ _,⟨⟨rfl,rfl,?_,by decide⟩,⟨rfl,rfl,rfl,rfl,rfl,?_,
    fun _ => ⟨rfl,rfl⟩⟩,rfl⟩,rfl,rfl⟩
  · simp [BookWork.allocation,flow,BookWork.stamp,BookCashElectionTests.hearing,Surety.Moment.before]
  · intro f bad; cases bad <;> contradiction

theorem creditors :
    ∃ p, Consistency.Composition.Witness IntercreditorConsistency.allocation
      (BookWork.allocation file hearing (flow 4)) p ∧
      p.claims.junior = 8 ∧ p.claims.senior = 5 ∧ p.stillToForward = 2 ∧ p.claims.total = 13 := by
  obtain ⟨p,w,junior,senior,left,total⟩ := combined.2.2.1.2.1.2
  change p.claims.senior + 3 = 8 at senior
  change p.stillToForward + 3 = 5 at left
  change p.claims.total + 6 = 19 at total
  exact ⟨p,w,junior,by omega,by omega,by omega⟩

example : BookWork.lossBy file quote 23 .deal = 8 := by rfl
example : BookWork.lossBy file quote 23 .current = 13 := by rfl
example : BookWork.lossBy file quote 23 .expense = 11 := by rfl
example : ¬ collectionLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 8 4 := by
  intro wrong
  have bad := ((collection_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 8 4).mp wrong).2.2.1
  contradiction

end Obligations.Audit.BookCashCollectionTests
