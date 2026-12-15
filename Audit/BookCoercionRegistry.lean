import Audit.BookCoercionPlan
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

theorem all_active (i : Paragraphs.Paragraph × Unit)
    (b : Assessment (Lawsuits String String) Unit) :
    (W).active i b = true := by
  change ((selectTag i.1).isSome || true) = true
  simp

theorem all_tests (hist : Lawsuits String String) (js : List Unit)
    (ks : List (Columns (BookBankGap.Field ⊕
      (((((((GKey ⊕ PriceKey) ⊕ PathKey) ⊕ GroupKey) ⊕ WorkKey) ⊕ ExchangeKey) ⊕ TillKey) ⊕ FinalKey))))
    (low : 0 ≤ delta) (high : delta ≤ 30) :
    completeTest (location limited endDate 8 D) (BookColumns.plan R W) sarbash
      (stamp endDate 8 hist) js ks := by
  have good := (plan_exact mode part objected intact yes seq delta).mpr ⟨low,high⟩
  exact (all_paragraphs (location limited endDate 8 D) _ _ _).mp good (stamp endDate 8 hist) rfl js ks

theorem checked_balances (low : 0 ≤ delta) (high : delta ≤ 30) :
    plan mode part objected intact yes seq delta ∧
    ∃ (ans : Block.values K) (z : FinalAnswers String),
      Block.solved ⟨none,.prohibited⟩ sarbash K C ans ∧
      checkedWork mode (fun i => ans (.inl (.inl (.inr i)))) ∧
      finalSolved F ⟨none,.prohibited⟩ sarbash z ∧ finalLaw F sarbash z ∧
      finalBalance F counter (fun i => ans (.inl (.inl (.inr i)))) (fun i => ans (.inr i)) z ∧
      (∀ other, finalSolved F ⟨none,.prohibited⟩ sarbash other → finalReport F other = finalReport F z) := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  have bank : bankOK BookBankGap.actual (some delta) = true :=
    (BookBankGap.test_exact _ _ _).mpr ((BookBankGap.actual_range delta).mpr ⟨low,high⟩)
  obtain ⟨works,ans,sol,_,_,_,_,_,_,_,_,_,_,_,_,z,w,law,bal,unique⟩ :=
    joint105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j examined groupCase (job mode) returned counter F
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV matching.2 allowed bank
    (end_link mode part objected intact yes seq)
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link (valid mode) invoice_link path_ok attempt_ok
    (continued_work mode) continued_link ⟨separateBills.1,separateBills.2.1⟩ separateBills.2.2
  exact ⟨works,ans,z,sol,amounts_exact mode _ (fun i => sol (.inl (.inl (.inr i)))),w,law,bal,unique⟩


end Obligations.Audit.BookCoercion
