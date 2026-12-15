import Audit.BookDocumentSource
import Audit.BookDocumentSearch
namespace Obligations.Audit.BookFill.ChargeTests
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
open Documents
variable (file : BookBankGap.Case) (gap : Option Int)
local notation "F" => finish true true true true Sequence.deathFirst
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
local notation "A" => withBank file gap T
local notation "S" => withTitle limited partialSale provedIV 5 endDate enteredIV accountMinor A
local notation "Cells" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 partialSale) both 300 (withIV limited 1500 endDate partialSale provedIV S))))))
local notation "Terms0" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest Terms0 Cells
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 D

private theorem valid_block : Block.valid Terms0 sarbash K C := by
  obtain ⟨a1,_,_,_⟩ := guarantee_read (L over) "кандидат" rates award2 snd2.review P Terms0 sarbash check2 rfl rfl
  have a2 := price_valid (L over) invoice true 50 Terms0 sarbash invoice_link
  have a3 := path_legal continued invoice j Terms0 sarbash path_ok attempt_ok
  have a4 := group_valid groupCase Terms0 sarbash
  have a5 := work_valid repair Terms0 sarbash repairOK
  have a6 := exchange_valid returned Terms0 sarbash
  have a7 := till_valid counter Terms0 sarbash counter_link.checked
  exact (combined_valid ..).mpr ⟨(combined_valid ..).mpr ⟨(combined_valid ..).mpr
    ⟨(combined_valid ..).mpr ⟨(combined_valid ..).mpr ⟨(combined_valid ..).mpr ⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩

theorem independent_bank :
    works R (BookColumns.plan R W) (histories endDate 8) sarbash ↔ bankOK file gap = true := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  obtain ⟨answers,computed⟩ := Block.exists_solution _ _ _ _ valid_block
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  have main := close_exact limited Q Terms0 1500 100 c 1500 cappedOut endDate 8 500 (some 16) 40
    staff (evidence true) none ordinary both 300 5 partialSale provedIV enteredIV accountMinor file gap K C F
    (till_last groupCase counter) checked run before after (by decide) (by rw [pr]; decide) link
    (fault_valid true) staff_link (by rfl) minor staff_valid (by unfold balancedBefore; decide)
    resaleMinor registeredMinor answers valid_block (finish_ok true true true true .deathFirst) computed
  have docOK : sameDocument limited partialSale provedIV endDate enteredIV := by rfl
  rw [all_paragraphs (location limited endDate 8 D)]
  exact main.trans ((and_iff_right docOK).trans (and_iff_right allowed))

end Obligations.Audit.BookFill.ChargeTests
