import Audit.BookDoubtPreserve
namespace Obligations.Audit.BookDoubt
open BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion
variable (mode : Reading)
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  revised (priceSource invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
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

variable (other day amount cash : Nat) (d : Distribution) (acct : Collection String String d)
local notation "S" => withTitle limited d provedIV 5 endDate enteredIV acct A
local notation "Cells" => (plus limited 1500 other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) both cash (withIV limited 1500 endDate d provedIV S))))))
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) Cells
local notation "R" => refsAt (location limited endDate day D)
local notation "W" => whole limited (receive cappedOut 5 d) 1500 1500 other endDate day amount D
variable (sale : Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate day amount both cash 5 d)
  (deal : ResaleOK limited d provedIV 5 endDate) (valid : TitleOK limited d provedIV endDate enteredIV acct)
  (docOK : sameDocument limited d provedIV endDate enteredIV) (bank : 0 ≤ delta ∧ delta ≤ 30)


local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

theorem dataReady : Block.valid Terms₀ sarbash K C := by
  have p := price_valid (L over) invoice true 50 Terms₀ sarbash invoice_link
  have h : Block.valid Terms₀ sarbash G H := (combined_valid ..).mpr ⟨ready,p⟩
  have n : Block.valid Terms₀ sarbash M N := (combined_valid ..).mpr
    ⟨h,path_legal continued invoice j Terms₀ sarbash path_ok attempt_ok⟩
  have y : Block.valid Terms₀ sarbash J Y :=
    (combined_valid ..).mpr ⟨n,group_valid groupCase Terms₀ sarbash⟩
  have u : Block.valid Terms₀ sarbash Z U := (combined_valid ..).mpr
    ⟨y,work_valid (job mode) Terms₀ sarbash (BookCoercion.valid mode)⟩
  have o : Block.valid Terms₀ sarbash E O :=
    (combined_valid ..).mpr ⟨u,exchange_valid returned Terms₀ sarbash⟩
  exact (combined_valid ..).mpr ⟨o,till_valid counter Terms₀ sarbash counter_link.checked⟩

theorem range105 (hs : Realized limited Q Terms₀ cappedOut endDate day amount both cash 5 d)
    (hd : ResaleOK limited d provedIV 5 endDate) (hv : TitleOK limited d provedIV endDate enteredIV acct)
    (hm : sameDocument limited d provedIV endDate enteredIV) :
    works R (BookColumns.plan R W) (histories endDate day) sarbash ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have legal := dataReady mode
  obtain ⟨y,h⟩ := Block.exists_solution _ _ _ _ legal
  have main := close_exact limited Q Terms₀ 1500 other c 1500 cappedOut endDate day amount (some 16) 40
    staff (evidence true) none ordinary both cash 5 d provedIV enteredIV acct
    BookBankGap.actual (some delta) K C F (till_last groupCase counter)
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) hs staff_valid (by unfold balancedBefore; decide) hd hv
    y legal (finish_ok part objected intact yes seq) h
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  rw [all_paragraphs (location limited endDate day D)]
  exact main.trans ((and_iff_right hm).trans ((and_iff_right allowed).trans
    ((BookBankGap.test_exact ..).trans (BookBankGap.actual_range delta))))

end Obligations.Audit.BookDoubt
