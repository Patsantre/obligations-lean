import Audit.BookChoiceTill
import Audit.BookOverlapTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
variable (t : BookSanctions.Terms String String)
local notation "Q" => ctx t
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

def files (delta : Observed) : Events.Archive String :=
  ⟨entries,[bankEntry],[Q],[(bankId bankEntry,delta.val)]⟩

noncomputable def branch (delta : Observed)
    (other day amount cash : Nat) (d : Distribution) (acct : Collection String String d)
    (sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount both cash 5 d)
    (deal : ResaleOK limited d provedIV 5 endDate) (valid : TitleOK limited d provedIV endDate enteredIV acct)
    (docOK : sameDocument limited d provedIV endDate enteredIV)
    (actual : reconstruct entries (debtOf limited) endDate day = some (limited,receive cappedOut 5 d))
    (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid Q) : Trial (files t delta) sarbash := by
  have court : courtAt (files t delta) (courtId Q) = some Q := by simp [courtAt,files,unique]
  have amt : amountAt (files t delta) (bankId bankEntry) = some delta.val := rfl
  have bank : Events.bankAt (files t delta) (bankId bankEntry) = some bankEntry := by
    simp [Events.bankAt,files,unique]
  exact Events.prepare limited Q ⟨none,.prohibited⟩ 1500 other c 1500 cappedOut endDate day amount 40
    staff (evidence true) none ordinary both cash 5 d provedIV enteredIV acct
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta.val) invoice true 50 continued j groupCase repair returned (atCounter t) F (files t delta)
    ok limited_run.1 limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide) limited_run.2.2.2.2.1 (fault_valid true) staff_link
    (by rfl) sale staff_valid (by unfold balancedBefore; decide) deal valid
    (finish_ok part objected intact yes seq) check2 rfl rfl (counter_open t kind ok) repairOK invoice_link path_ok attempt_ok
    docOK
    ((BookBankGap.test_exact BookBankGap.actual delta.val sarbash).mpr
      ((BookBankGap.actual_range delta.val).mpr delta.property))
    rfl actual bank court (fun _ h => amt.trans h)

noncomputable def scenarios (delta : Observed) (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid Q) :
    Bool → Trial (files t delta) sarbash
  | false => branch t true true true true .deathFirst delta 100 8 500 300 partialSale accountMinor
      ⟨minor.valid,minor.afterInterest,minor.booked,minor.ended,minor.start,minor.atReceipt,minor.split,minor.dueNow⟩ resaleMinor registeredMinor (by rfl) revision_check.2.1 kind ok
  | true => branch t false false false false .liquidationFirst delta 200 9 300 700 majorSale accountMajor
      ⟨laterSale.valid,laterSale.afterInterest,laterSale.booked,laterSale.ended,laterSale.start,laterSale.atReceipt,laterSale.split,laterSale.dueNow⟩ resaleMajor registeredMajor (by rfl) revision_check.2.2.1 kind ok

end Obligations.Audit.BookFill.ChargeTests
