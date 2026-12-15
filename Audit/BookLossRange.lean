import Audit.BookDoubtComplete
namespace Obligations.Audit.BookLossRange
open BookDoubt
open BookAuthorArchive
open BookFill BookFill.ChargeTests BookCoercion
section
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
open BookBankGap (fromLedger passes within)
variable (loss : Nat) (limit : loss ≤ 450)
def observedCase := fromLedger (L over) award2 loss none limit (by intro _ bad; contradiction)
def interval (n : Nat) (d : Int) : Prop :=
  0 ≤ d ∧ d ≤ 30 ∧ d ≤ n ∧ (n : Int) ≤ d + 420
variable (delta : Int)
theorem exactLoss : passes (observedCase loss limit) delta = true ↔ interval loss delta := by
  simp only [passes,within,Bool.or_eq_true,decide_eq_true_iff]
  change ((↑(loss - 420) : Int) ≤ delta + 0 ∧ delta + 0 ≤ ↑(min loss 30)) ∨
    ((↑(loss - 420) : Int) ≤ delta + 0 ∧ delta + 0 ≤ ↑(min loss 30)) ↔ _
  unfold interval
  omega

local notation "A" => withBank (observedCase loss limit) (some delta) T

variable (other day amount cash : Nat) (d : Distribution) (acct : Collection String String d)
local notation "S" => withTitle limited d provedIV 5 endDate enteredIV acct A
local notation "Cells" => (plus limited 1500 other c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 d) both cash (withIV limited 1500 endDate d provedIV S))))))
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) Cells
local notation "R" => refsAt (location limited endDate day D)
local notation "W" => whole limited (receive cappedOut 5 d) 1500 1500 other endDate day amount D


local notation "Terms₀" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

theorem range105 (hs : Realized limited Q Terms₀ cappedOut endDate day amount both cash 5 d)
    (hd : ResaleOK limited d provedIV 5 endDate) (hv : TitleOK limited d provedIV endDate enteredIV acct)
    (hm : sameDocument limited d provedIV endDate enteredIV) :
    works R (BookColumns.plan R W) (histories endDate day) sarbash ↔ interval loss delta := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have legal := dataReady mode
  obtain ⟨y,h⟩ := Block.exists_solution _ _ _ _ legal
  have main := close_exact limited Q Terms₀ 1500 other c 1500 cappedOut endDate day amount (some 16) 40
    staff (evidence true) none ordinary both cash 5 d provedIV enteredIV acct
    (observedCase loss limit) (some delta) K C F (till_last groupCase counter)
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) hs staff_valid (by unfold balancedBefore; decide) hd hv
    y legal (finish_ok part objected intact yes seq) h
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  rw [all_paragraphs (location limited endDate day D)]
  exact main.trans ((and_iff_right hm).trans ((and_iff_right allowed).trans
    (exactLoss loss limit delta)))

def solution := works R (BookColumns.plan R W) (histories endDate day) sarbash

def dated (date : Bool) (n : Nat) (h : n ≤ 450) (z : Int) :=
  if date then solution .author false false false false .liquidationFirst n h z
    200 9 300 700 majorSale accountMajor
  else solution .author true true true true .deathFirst n h z
    100 8 500 300 partialSale accountMinor

theorem dated_iff (date : Bool) : dated date loss limit delta ↔ interval loss delta := by
  cases date
  · exact range105 .author true true true true .deathFirst loss limit delta
      100 8 500 300 partialSale accountMinor minor resaleMinor registeredMinor rfl
  exact range105 .author false false false false .liquidationFirst loss limit delta
    200 9 300 700 majorSale accountMajor laterSale resaleMajor registeredMajor rfl

end
section
variable (loss : Nat) (limit : loss ≤ 450)
theorem realized (date : Bool) : ∃ z, dated date loss limit z := by
  refine ⟨↑(loss - 420), (dated_iff loss limit _ date).mpr ?_⟩
  unfold interval
  omega
end
variable (delta : Int)
def rejected (date : Bool) (z : Int) (u v : Nat) :=
  timeline ∧ dated date 0 (by decide) z ∧
    afterReview [] ⟨16,1⟩ = .ok (u,v) ∧ z = (u : Int)

theorem rejected_iff (date : Bool) (u v : Nat) :
    rejected date delta u v ↔ delta = 0 ∧ u = 0 ∧ v = 0 := by
  unfold rejected
  rw [dated_iff, laterRejected.2]
  simp only [Except.ok.injEq,Prod.mk.injEq,interval]
  have t : timeline := ⟨copy.1,messages.1,sequence⟩
  constructor
  · rintro ⟨_,h,i,_⟩
    omega
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨t,by decide,⟨rfl,rfl⟩,rfl⟩

theorem cleared (date : Bool) : rejected date 0 0 0 :=
  (rejected_iff (delta := 0) (date := date) (u := 0) (v := 0)).mpr ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookLossRange
