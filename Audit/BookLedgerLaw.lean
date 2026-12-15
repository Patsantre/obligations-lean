import Audit.BookLedgerRead
namespace Obligations.Audit.BookLedger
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
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued invoice j)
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

def workAt (o : O₀) : BookReadingCase.Work := fun i => (K).read o (.inl (.inl (.inr i)))

def tillAt (o : O₀) : (tillBlock counter).values := fun i => (K).read o (.inr i)

def endAt (o : O₀) : FinalSheet F := fun i => o (finalColumn i)

local notation "work₀" => workAt part objected intact yes seq
local notation "till₀" => tillAt part objected intact yes seq
local notation "end₀" => endAt part objected intact yes seq

def linked (o : O₀) :=
  BookCoercion.checkedWork mode ((work₀) o) ∧
  Block.solved terms₀ sarbash (workBlock String) (workSource (BookCoercion.job mode)) ((work₀) o) ∧
  Block.solved terms₀ sarbash (tillBlock counter) (tillSource counter) ((till₀) o) ∧
  tillLaw counter ((till₀) o) (some 16) ∧
  ∃ z, finalSolved F terms₀ sarbash z ∧ finalLaw F sarbash z ∧
    finalBalance F counter ((work₀) o) ((till₀) o) z ∧ (end₀) o = finalReport F z

theorem every (o : O₀) (ok : accepted mode part objected intact yes seq delta xs o) :
    linked mode part objected intact yes seq o := by
  obtain ⟨_,sol,z,fin,visible⟩ := extract mode part objected intact yes seq delta xs o ok
  have w : Block.solved terms₀ sarbash (workBlock String) (workSource (BookCoercion.job mode))
      ((work₀) o) := fun i => sol (.inl (.inl (.inr i)))
  have t : Block.solved terms₀ sarbash (tillBlock counter) (tillSource counter) ((till₀) o) :=
    fun i => sol (.inr i)
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  have cash := (till_exact counter terms₀ _ Q counter_link t (some 16)).mpr allowed
  have law := final_read F terms₀ sarbash z (finish_ok part objected intact yes seq) fin
  have work := work_read _ terms₀ sarbash _ (BookCoercion.valid mode) w
  exact ⟨BookCoercion.amounts_exact mode _ w,w,t,cash,z,fin,law,
    final_balance F sarbash counter _ _ _ _ (BookCoercion.end_link mode part objected intact yes seq)
      work cash law,funext visible⟩

end Obligations.Audit.BookLedger
