import Audit.BookCoherenceDecision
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


open Origin
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq


variable (x : Option Nat) (gap : Option Int)

def scenario105 := allHistories limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 500 x 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    gap invoice true 50 continued j groupCase repair returned (atCounter t) F

theorem scenario_exact (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid Q) :
    scenario105 t part objected intact yes seq x gap ↔ check105 Q BookBankGap.actual x gap = true := by
  have sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate 8 500 both 300 5 partialSale :=
    ⟨minor.valid,minor.afterInterest,minor.booked,minor.ended,minor.start,minor.atReceipt,minor.split,minor.dueNow⟩
  exact computed105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 500 x 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    gap invoice true 50 continued j groupCase repair returned (atCounter t) F
    ok limited_run.1 limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide) limited_run.2.2.2.2.1 (fault_valid true) staff_link
    (by rfl) sale staff_valid (by unfold balancedBefore; decide) resaleMinor registeredMinor
    (finish_ok part objected intact yes seq) check2 rfl rfl (counter_open t kind ok) repairOK invoice_link path_ok attempt_ok

end Obligations.Audit.BookFill.ChargeTests
