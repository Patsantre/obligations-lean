import Audit.BookRanksLimit
namespace Obligations.Audit.BookRanks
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


def expanded (xs : List Row) :=
  verified mode part objected intact yes seq delta ∧
  ∃ (ans : Block.values K) (z : FinalAnswers String),
    Block.solved ⟨none,.prohibited⟩ sarbash K C ans ∧
    finalSolved F ⟨none,.prohibited⟩ sarbash z ∧ finalLaw F sarbash z ∧
    finalBalance F counter (fun i => ans (.inl (.inl (.inr i)))) (fun i => ans (.inr i)) z ∧
    checkedWork mode (fun i => ans (.inl (.inl (.inr i)))) ∧
    ∃ r q, recorded (ledger mode) (ans (.inl (.inl (.inr .priority)))) r ∧
      matchesRows 8 (r::xs) q ∧
      q.claims.total + total Row.paid (r::xs) = 8 + total Row.opening (r::xs)

theorem expanded105 (xs : List Row) :
    expanded mode part objected intact yes seq delta xs ↔
      (0 ≤ delta ∧ delta ≤ 30) ∧ total Row.promised xs ≤ 3 := by
  constructor
  · rintro ⟨v,ans,z,sol,_,_,_,_,r,q,h,m,_⟩
    have read := three_units mode (fun i => ans (.inl (.inl (.inr i))))
      (fun i => sol (.inl (.inl (.inr i))))
    exact ⟨(verified_exact ..).mp v,(read.2.2.2 xs).mp ⟨r,q,h,m⟩⟩
  rintro ⟨⟨lo,hi⟩,le⟩
  obtain ⟨_,ans,z,sol,work,fin,law,bal,_⟩ :=
    checked_balances mode part objected intact yes seq delta lo hi
  have read := three_units mode (fun i => ans (.inl (.inl (.inr i))))
    (fun i => sol (.inl (.inl (.inr i))))
  obtain ⟨r,q,h,m⟩ := (read.2.2.2 xs).mpr le
  exact ⟨(verified_exact ..).mpr ⟨lo,hi⟩,ans,z,sol,fin,law,bal,work,r,q,h,m,once _ _ _ m⟩

end Obligations.Audit.BookRanks
