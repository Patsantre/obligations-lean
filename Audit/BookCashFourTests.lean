import Audit.BookCashFour
import Audit.BookCashScopeTests
namespace Obligations.Audit.BookCashFourTests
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

open BookCashExitTests (account consent linked)
open PersonalLiquidationConsistency (Sequence)


theorem exact_result (part objected intact yes : Bool) (seq : Sequence) (certain : Bool)
    (amount : Nat) (choice : Option Nat) (delta : Int) :
    (∃ o, jointFour d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base choice request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes seq certain amount 50 none (show 50 ≤ 130 by decide) (by intro _ bad; contradiction) delta o) ↔
      (2 ≤ amount ∧ amount ≤ (if certain then 2 else 5)) ∧ choice = some 16 ∧ delta = -1 := by
  rw [joint_four_test d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base choice request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes seq certain amount 50 none (show 50 ≤ 130 by decide) (by intro _ bad; contradiction) BookCashTests.admitted delta, BookCashScopeTests.scenarios]
  have cond : BookRevaluation.conditions d days := BookCashTests.admitted.2.2.2.2.2.2.2.2
  rw [BookSanctions.filed _ cond.2.2.2.1 (doc := BookSanctionTests.doc 16) rfl rfl choice]
  simp only [BookBankGap.passes,BookBankGap.within,Bool.or_eq_true,decide_eq_true_iff]
  change (2 ≤ amount ∧ amount ≤ (if certain then 2 else 5)) ∧ BookReadings.sarbash = BookReadings.sarbash ∧
    choice = some 16 ∧ (((0:Int) ≤ delta+1 ∧ delta+1 ≤ 0) ∨ (0 ≤ delta+1 ∧ delta+1 ≤ 0)) ↔ _
  have eq : ((0:Int) ≤ delta+1 ∧ delta+1 ≤ 0) ↔ delta = -1 := by omega
  simp only [eq, or_self,true_and]

end Obligations.Audit.BookCashFourTests
