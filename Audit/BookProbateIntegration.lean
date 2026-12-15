import Audit.BookProbateFields
namespace Obligations.Audit.BookProbate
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
variable (v : Option Nat)
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows (revalue v) invoice j)
local notation "J" => pluralBlock groupCase
local notation "Y₀" => combineSource M (groupBlock groupCase) (groupApart groupCase) N (groupSource groupCase)
local notation "Z" => workBundle groupCase
variable (mode : BookCoercion.Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y₀ (workSource (BookCoercion.job mode))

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


local notation "Y" => rowsAt part objected intact yes seq
local notation "okSheet" => accepted v mode part objected intact yes seq delta xs

theorem request105 (n : Nat) :
    (∃ o, okSheet o ∧ observed (Y o) = .ok (account n)) ↔
      (0 ≤ delta ∧ delta ≤ 30) ∧ ∃ k, v = some k ∧ 35 ≤ k ∧
        ((n < 80 ∧ k = n + 35) ∨ (n = 80 ∧ 115 ≤ k)) := by
  rw [← amount_exact,← exists105 v mode part objected intact yes seq delta xs]
  constructor
  · rintro ⟨o,h,e⟩
    exact ⟨⟨o,h⟩,(read105 _ _ _ _ _ _ _ _ _ _ h).1.symm.trans e⟩
  rintro ⟨⟨o,h⟩,e⟩
  exact ⟨o,h,(read105 _ _ _ _ _ _ _ _ _ _ h).1.trans e⟩

theorem identified (u : Option Nat) (o : O₀) (left : okSheet o)
    (right : accepted u mode part objected intact yes seq delta xs o) : v = u := by
  have a := (read105 _ _ _ _ _ _ _ _ _ _ left).2.1
  have b := (read105 _ _ _ _ _ _ _ _ _ _ right).2.1
  have eq := a.symm.trans b
  simpa using eq

theorem original105 (o : O₀)
    (h : BookLedger.accepted mode part objected intact yes seq delta xs o) :
    observed (Y o) = .ok (account 50) := by
  have old : accepted (some 85) mode part objected intact yes seq delta xs o := h
  exact (read105 _ _ _ _ _ _ _ _ _ _ old).1.trans original

end Obligations.Audit.BookProbate
