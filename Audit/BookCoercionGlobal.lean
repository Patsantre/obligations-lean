import Audit.BookCoercionRegistry
import Audit.BookGroundDecision
namespace Obligations.Audit.BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
variable (mode : Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (job mode))

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D


def verified := BookGround.verified105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j groupCase (job mode) returned counter F

theorem verified_exact :
    verified mode part objected intact yes seq delta ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have main := BookGround.check_verified105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j groupCase (job mode) returned counter F
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link (valid mode) invoice_link path_ok attempt_ok
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold verified
  rw [main,Origin.check_exact _ _ checked,and_iff_right allowed]
  change BookBankGap.passes BookBankGap.actual delta = true ↔ _
  exact (BookBankGap.test_exact ..).trans (BookBankGap.actual_range delta)

def primary := verified .author part objected intact yes seq delta

theorem author105 : primary part objected intact yes seq delta ↔ 0 ≤ delta ∧ delta ≤ 30 :=
  verified_exact .author part objected intact yes seq delta

end Obligations.Audit.BookCoercion
