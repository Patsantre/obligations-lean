import Audit.BookBasisLocal
namespace Obligations.Audit.BookBasis
open BookFill BookFill.ChargeTests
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


variable (hist : Lawsuits String String)
def localCase := atJournal limited Q ⟨none,.prohibited⟩ hist 1500 100 c 1500 cappedOut endDate 8 500 x 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    gap invoice true 50 continued j groupCase repair returned (atCounter t) F

theorem local_archive :
    localCase t part objected intact yes seq x gap hist ↔
    scenario105 t part objected intact yes seq x gap := by
  exact arbitrary limited Q ⟨none,.prohibited⟩ hist 1500 100 c 1500 cappedOut endDate 8 500 x 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    gap invoice true 50 continued j groupCase repair returned (atCounter t) F limited_run.1 limited_run.2.1
    limited_run.2.2.1 (by decide) minor.dueNow

theorem local_compute (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid Q) :
    localCase t part objected intact yes seq x gap hist ↔ check105 Q BookBankGap.actual x gap = true :=
  (local_archive ..).trans (scenario_exact _ _ _ _ _ _ _ _ kind ok)

end Obligations.Audit.BookBasis
