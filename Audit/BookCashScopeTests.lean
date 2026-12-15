import Audit.BookCashScope
import Audit.BookCashExitTests
namespace Obligations.Audit.BookCashScopeTests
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

theorem priority : (race account "старший").supported (t account 8) (t account 9) := by
  refine ⟨Or.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,
    ⟨t account 2,t account 4,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl⟩
  exact show "К" ≠ "старший" by decide

theorem riskResult : riskLaw account := (risk_exact account).mpr ⟨rfl,rfl,rfl⟩

theorem indexedSupport (seq : Sequence) : supportLaw account seq :=
  (support_exact account seq).mpr ⟨rfl,rfl,rfl⟩

theorem scenarios (part objected intact yes : Bool) (seq : Sequence) (certain : Bool) (amount : Nat) :
    coveredScenarios d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes seq certain amount ↔
      2 ≤ amount ∧ amount ≤ (if certain then 2 else 5) := by
  rw [coveredScenarios_exact]
  exact ⟨fun h => h.2.2.2.2,fun bounds => ⟨linked _ _ _ _,priority,riskResult,indexedSupport seq,bounds⟩⟩

theorem all_results (part objected intact yes : Bool) (seq : Sequence) (certain : Bool)
    (x y : Nat) (z' : Bool) (amount : Nat) :
    coveredScenarios d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes) x y z' seq certain amount ↔
      x = (if part then 2 else 0) ∧ y = (if objected then 5 else if intact then 2 else 5) ∧
        z' = yes ∧ 2 ≤ amount ∧ amount ≤ (if certain then 2 else 5) := by
  have witness := (scenarios part objected intact yes seq certain 2).mpr
    ⟨Nat.le_refl _,by cases certain <;> decide⟩
  exact agree_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) BookCashExchangeTests.terms BookReadings.sarbash file hearing award 14 completed issuer proof (incident .delegated) 9 (BookWork.result file "другая" (incident .delegated)) true quote false 11 23 .expense (flow 4) 4 5 4 2 (by decide) (by decide) part objected intact (consent yes)
      (if part then 2 else 0) (if objected then 5 else if intact then 2 else 5) yes seq certain 2 x y z' witness amount

end Obligations.Audit.BookCashScopeTests
