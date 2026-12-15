import Audit.BookCashBankRunTests
import Audit.BookCashDepositTests
import Audit.BookCashCoDebtorsTests
import Audit.BookCashClaimantsTests
import Audit.BookCashExchange

namespace Obligations.Audit.BookCashExchangeTests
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
open BookCashDepositTests (account)
open BookReadings (sarbash plenum54)

def terms : BookOmission.Clause :=
  {records := [⟨5,4,by decide⟩],delivery := .received 5,
   grant := {clause := true,agreedFee := 7},breach := true}

def sameDay : Instruction .notary := {held with rows := [(4,.debtorAsks),(4,.refundDebtor)]}

def joint (i : Instruction .notary) (ok : (submit 4 i).isSome = true)
    (c : BookOmission.Clause) (profile : BookReadings.Profile) (balance : Nat) :=
  exchangeLaw d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool i (lodged i ok) c profile balance

theorem afterRefund : joint refund rfl terms sarbash 10 :=
  (exchange_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool refund (lodged refund rfl) terms sarbash 10).mpr
    ⟨BookCashClaimantsTests.restored,rfl⟩

theorem earlier (c : BookOmission.Clause) (r : BookReadings.Profile) (book : r.legalIncome = false) :
    joint sameDay rfl c r 10 := by
  apply (exchange_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool sameDay (lodged sameDay rfl) c r 10).mpr
  exact ⟨(lodged_exact d cash a z days (reg 300) [] questions cuts sale (contest 300) receipt base request .sarbash2016 h capped j refusalCase closing indexed rates sample award0 partialPlan result debtors pool sameDay (lodged sameDay rfl) 10).mpr
    ⟨prior,⟨rfl,rfl,rfl,by decide⟩,rfl⟩,by simp [book,sameDay,held]⟩

def assess (i : Instruction .notary) (ok : (submit 4 i).isSome = true)
    (c : BookOmission.Clause) (r : BookReadings.Profile) :=
  BookOmission.decision (account partialPlan) c
    (fullAtCut d days partialPlan result debtors (lodged i ok)) i.asOf r

example : assess refund rfl terms sarbash = .ok (none,some 0) := by rfl
example : assess sameDay rfl terms sarbash = .ok (some 5,none) := by rfl
example : assess sameDay rfl terms plenum54 = .ok (some 5,some 0) := by rfl
example : assess sameDay rfl {terms with breach := false} sarbash = .ok (some 5,some 7) := by rfl
example : assess sameDay rfl {terms with delivery := .received 3} sarbash = .ok (none,some 0) := by rfl
example : assess sameDay rfl {terms with records := [⟨6,4,by decide⟩]} sarbash =
    .error .evidenceMissing := by rfl
example : assess sameDay rfl {terms with records := [⟨5,3,by decide⟩]} sarbash =
    .error .evidenceMissing := by rfl
example : assess refund rfl {terms with records := []} sarbash = .ok (none,some 0) := by rfl

theorem boundary :
    ∃ pos : 0 < (account partialPlan).price,
      BookExchange.claim (account partialPlan) pos 90 5 10 ∧
      ¬ BookExchange.claim (account partialPlan) pos 90 5 11 := by
  have law : ∃ pos, BookExchange.law (account partialPlan) pos 90 5 10 :=
    afterRefund.2.2.2.2.1
  obtain ⟨pos,_,_,all⟩ := law
  exact ⟨pos,((all 10).1.trans (all 10).2).mpr (by decide),
    fun h => (by decide : ¬ (0 < 11 ∧ 11 ≤ 10)) (((all 11).1.trans (all 11).2).mp h)⟩

end Obligations.Audit.BookCashExchangeTests
