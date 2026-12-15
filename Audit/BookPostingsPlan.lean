import Audit.BookProbateIntegration
namespace Obligations.Audit.BookPostings
open BookFill BookFill.ChargeTests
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
variable (path : DebtPath String)
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows path invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
variable (mode : BookCoercion.Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (BookCoercion.job mode))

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
local notation "Supply₀" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))

local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)
local notation "D" => rest terms₀ Supply₀
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D
local notation "O₀" => Full (Block.fields K String String (FinalValue F))
local notation "bk" => BookColumns.book R W
variable (xs : Lawsuits String String)

def plan := works R (BookColumns.plan R W) (histories endDate 8) sarbash

theorem plan_exact (valid : PathOK path) :
    plan path mode part objected intact yes seq delta ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have main := all105_closed limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) invoice true 50 path j groupCase (BookCoercion.job mode) returned counter F
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link (BookCoercion.valid mode) invoice_link valid attempt_ok
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  change plan path mode part objected intact yes seq delta ↔ _ at main
  rw [main,and_iff_right matching.2,and_iff_right allowed]
  change BookBankGap.passes BookBankGap.actual delta = true ↔ _
  exact (BookBankGap.test_exact ..).trans (BookBankGap.actual_range delta)


open BookLedger (tailOne tailGroup readFinal)
def accepted (o : O₀) := ∀ i, BookColumns.accepts R W (stamp endDate 8 xs) sarbash o i

theorem extract (o : O₀) (yes₀ : accepted path mode part objected intact yes seq delta xs o) :
    BookBankGap.possible BookBankGap.actual (some delta) sarbash (bankAt o) ∧
    Block.solved terms₀ sarbash K C ((K).read o) ∧
    ∃ z, finalSolved F terms₀ sarbash z ∧ ∀ i, o (finalColumn i) = finalReport F z i := by
  have extra := (whole_exact limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate
    8 0 D xs sarbash o).mp yes₀
  have h := (fits_iff limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
    terms₀ xs sarbash Supply₀ o).mp extra.2
  unfold plus withCharges withOffset withActor withBond withIV withTitle at h
  repeat' replace h := tailOne h
  have a := tailGroup h
  obtain ⟨bank,t⟩ := (bank_all_fit terms₀ xs sarbash _ _ o T).mp a
  obtain ⟨b,last⟩ := (Block.fit_all terms₀ xs sarbash K C o _).mp t
  exact ⟨bank,b,readFinal F K (till_last groupCase counter) xs o last⟩


end Obligations.Audit.BookPostings
