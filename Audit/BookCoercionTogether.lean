import Audit.BookCoercionTests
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


def conclusions :=
  verified mode part objected intact yes seq delta ∧
  ∃ (ans : Block.values K) (z : FinalAnswers String),
    Block.solved ⟨none,.prohibited⟩ sarbash K C ans ∧
    finalSolved F ⟨none,.prohibited⟩ sarbash z ∧ finalLaw F sarbash z ∧
    finalBalance F counter (fun i => ans (.inl (.inl (.inr i)))) (fun i => ans (.inr i)) z ∧
    sharedBalance groupCase (fun i => ans (.inl (.inl (.inl (.inr i))))) ∧
    (∀ claim, ans (.inl (.inl (.inl (.inr .personal)))) claim ↔
      BookParties.right (BookParties.groupRelation groupCase) (BookParties.query claim) ∧
        (SeveralDebtors.record groupCase.facts (groupCase.group.parties.member groupCase.affected)
          groupCase.event claim.respondent).PassesTwoChecks) ∧
    checkedWork mode (fun i => ans (.inl (.inl (.inr i)))) ∧
    (∀ p, (ans (.inl (.inl (.inr .retained)))).2 ("К","Д",p) →
       ans (.inl (.inl (.inr .choice))) = some p ∧
       ans (.inl (.inl (.inr .substitute))) ≠ some p)

theorem together :
    conclusions mode part objected intact yes seq delta ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  constructor
  · intro h
    exact (verified_exact ..).mp h.1
  rintro ⟨lo,hi⟩
  obtain ⟨_,ans,z,sol,work,fin,law,bal,_⟩ :=
    checked_balances mode part objected intact yes seq delta lo hi
  let group : Block.values (groupBlock groupCase) := fun i => ans (.inl (.inl (.inl (.inr i))))
  have gs : Block.solved ⟨none,.prohibited⟩ sarbash (groupBlock groupCase) (groupSource groupCase)
      group := fun i => sol (.inl (.inl (.inl (.inr i))))
  refine ⟨(verified_exact ..).mpr ⟨lo,hi⟩,ans,z,sol,fin,law,bal,shared_balance _ _ _ _ gs,
    BookParties.matches_after_checks _ _ _ _ gs,work,?_⟩
  intro p h
  have wc := work_read (job mode) ⟨none,.prohibited⟩ sarbash
      (fun i => ans (.inl (.inl (.inr i)))) (valid mode) (fun i => sol (.inl (.inl (.inr i))))
  have hx := BookRemedies.remedy_scope _ _ wc p
  have hs : (job mode).file.seller = "К" := by cases mode <;> rfl
  have hb : (job mode).file.buyer = "Д" := by cases mode <;> rfl
  rw [hs,hb] at hx
  exact ⟨(hx.1.mp h).1,hx.2 h⟩

end Obligations.Audit.BookCoercion
