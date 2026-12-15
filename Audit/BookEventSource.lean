import Audit.BookEventJoint
import Audit.BookOverlapTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


open Events Origin Identity Documents
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq

noncomputable def eventSource (delta : Observed)
    (other day amount cash : Nat) (d : Distribution) (acct : Collection String String d)
    (sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount both cash 5 d)
    (deal : ResaleOK limited d provedIV 5 endDate) (valid : TitleOK limited d provedIV endDate enteredIV acct)
    (docOK : sameDocument limited d provedIV endDate enteredIV) : Source String sarbash :=
  Origin.build limited Q ⟨none,.prohibited⟩ 1500 other c 1500 cappedOut endDate day amount (some 16) 40
    staff (evidence true) none ordinary both cash 5 d provedIV enteredIV acct
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta.val) invoice true 50 continued j groupCase repair returned counter F
    checked limited_run.1 limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide) limited_run.2.2.2.2.1 (fault_valid true) staff_link
    (by rfl) sale staff_valid (by unfold balancedBefore; decide) deal valid
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link repairOK invoice_link path_ok attempt_ok
    docOK ((BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl)
    ((BookBankGap.test_exact BookBankGap.actual delta.val sarbash).mpr
      ((BookBankGap.actual_range delta.val).mpr delta.property))


noncomputable def revisions (delta : Observed) : Bool → Source String sarbash
  | false => eventSource true true true true .deathFirst delta 100 8 500 300 partialSale accountMinor
      minor resaleMinor registeredMinor (by rfl)
  | true => eventSource false false false false .liquidationFirst delta 200 9 300 700 majorSale accountMajor
      laterSale resaleMajor registeredMajor (by rfl)

def notice8 : Events.Sale String := ⟨debtOf limited,2,⟨5,0⟩,8,partialSale⟩
def notice9 : Events.Sale String := ⟨debtOf limited,2,⟨5,0⟩,9,majorSale⟩
def entries : Journal String String := ⟨[limited],[notice8,notice9]⟩

theorem revision_check :
    reconstruct entries (debtOf limited) endDate 7 = none ∧
    reconstruct entries (debtOf limited) endDate 8 = some (limited,receive cappedOut 5 partialSale) ∧
    reconstruct entries (debtOf limited) endDate 9 = some (limited,receive cappedOut 5 majorSale) ∧
    reconstruct {entries with sales := [notice9,notice8]} (debtOf limited) endDate 9 =
      some (limited,receive cappedOut 5 majorSale) ∧
    reconstruct {entries with sales := [notice8,{notice9 with reported := 8}]} (debtOf limited) endDate 8 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def bankEntry : Events.BankEntry String := ⟨L over,rates,50,none⟩
def archive (n : Int) : Events.Archive String :=
  ⟨entries,[bankEntry],[Q],[(bankId bankEntry,n)]⟩

end Obligations.Audit.BookFill.ChargeTests
