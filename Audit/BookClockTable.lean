import Audit.BookClockRegistry
namespace Obligations.Audit.BookClock
open BookPayer Consistency.Composition
open BookReceipt
open BookTerms
open BookRanks
open BookCoercion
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

variable (contract : BookPayments.Contract)
def altered := BookGround.verified105 limited Q ⟨none,.prohibited⟩ 1500 100 contract 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j groupCase (job mode) returned counter F

theorem altered_exact :
    altered mode part objected intact yes seq delta contract ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have main := BookGround.check_verified105 limited Q ⟨none,.prohibited⟩ 1500 100 contract 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j groupCase (job mode) returned counter F
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link (valid mode) invoice_link path_ok attempt_ok
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold altered
  rw [main,Origin.check_exact _ _ checked,and_iff_right allowed]
  change BookBankGap.passes BookBankGap.actual delta = true ↔ _
  exact (BookBankGap.test_exact ..).trans (BookBankGap.actual_range delta)


theorem arbitrary_contract :
    altered mode part objected intact yes seq delta contract ↔ verified mode part objected intact yes seq delta :=
  (altered_exact ..).trans (verified_exact ..).symm

open PerformanceTerm
variable (xs : List Row) (calendars : Calendar → Prop)

def uniformDates :=
  withPayers mode part objected intact yes seq delta xs ∧
  ∃ x y z, aligned c x y ∧
    Witness DatedPaymentConsistency.datedPayment (BookPayments.dated (file limited 1500 100 c)) z ∧
    ∀ cal, calendars cal →
      altered mode part objected intact yes seq delta (changes cal) ∧
      aligned (changes cal) x y ∧
      Witness DatedPaymentConsistency.datedPayment
        (BookPayments.dated (file limited 1500 100 (changes cal))) z

theorem uniform105 :
    uniformDates mode part objected intact yes seq delta xs calendars ↔
      ((0 ≤ delta ∧ delta ≤ 30) ∧ BookRanks.total Row.promised xs ≤ 3) ∧
      (∀ cal, calendars cal → 1 ∉ cal.closedDays ∧ 4 ∉ cal.closedDays) := by
  rw [← withPayers105]
  constructor
  · rintro ⟨h,x,y,z,a,_,all⟩
    exact ⟨h,fun cal i => (aligned_exact cal).mp ⟨x,y,a,(all cal i).2.1⟩⟩
  rintro ⟨h,ok⟩
  obtain ⟨x,y,z,a,_,w,_⟩ := (paired_exact {}).mpr (by decide)
  refine ⟨h,x,y,z,a,w,fun cal i => ⟨(arbitrary_contract ..).mpr h.1,?_,
    (direction_fixed ..).mp w⟩⟩
  obtain ⟨u,v,b,d⟩ := (aligned_exact cal).mpr (ok cal i)
  have ex := daysAfterDate_compatible _ _ _ _ _ a.1 b.1
  have ey := daysAfterDate_compatible _ _ _ _ _ a.2 b.2
  rwa [ex,ey]

end Obligations.Audit.BookClock
