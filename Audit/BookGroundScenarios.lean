import Audit.BookGroundDecision
namespace Obligations.Audit.BookGround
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

def audit105 := verified105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 500 x 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    gap invoice true 50 continued j groupCase repair returned (atCounter t) F

theorem audit_exact :
    audit105 t part objected intact yes seq x gap ↔ scenario105 t part objected intact yes seq x gap := by
  unfold audit105 scenario105
  rw [BookGround.family_exact]

theorem cases105 :
    (audit105 policy part objected intact yes seq x gap ↔ x = some 16 ∧ admittedDifference gap) ∧
    (audit105 pending part objected intact yes seq x gap ↔
      (∃ n, x = some n ∧ 12 ≤ n ∧ n ≤ 39) ∧ admittedDifference gap) ∧
    (audit105 tiny part objected intact yes seq x gap ↔ x = none ∧ admittedDifference gap) := by
  simp only [audit_exact]
  exact ⟨registered105 .., pending_range105 ..,minimum_gap105 ..⟩
end Obligations.Audit.BookGround
