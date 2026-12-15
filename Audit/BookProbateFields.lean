import Audit.BookProbatePlan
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


def rowsAt (o : O₀) : Rows :=
  fun i => (K).read o (.inl (.inl (.inl (.inl (.inr i)))))

local notation "Y" => rowsAt part objected intact yes seq

theorem rows_solved (o : O₀) (ok : accepted v mode part objected intact yes seq delta xs o) : outcome v (Y o) := by
  have sol := (extract _ _ _ _ _ _ _ _ _ _ ok).2.1
  exact fun i => sol (.inl (.inl (.inl (.inl (.inr i)))))

theorem read105 (o : O₀) (ok : accepted v mode part objected intact yes seq delta xs o) : observed (Y o) = readAt v ∧
    ((Y o) .heir).1 = ⟨.passed,[⟨"наследник",.estate v⟩],some ⟨11,0⟩⟩ ∧
    ((Y o) .defence).2 = (100,120) := by
  have h := rows_solved _ _ _ _ _ _ _ _ _ _ ok
  have p := path_read _ _ _ _ _ (revised_ok v) attempt_ok _ h
  exact ⟨exact_row v _ h,p.2.2.2.2.2.2.1,p.2.2.1⟩

theorem bounds (o : O₀) (ok : accepted v mode part objected intact yes seq delta xs o) : 0 ≤ delta ∧ delta ≤ 30 := by
  have bank := (extract _ _ _ _ _ _ _ _ _ _ ok).1
  obtain ⟨m,mw,total,_,e,_⟩ := (BookBankGap.ledger_range (L over) award2 50 none
    check2.2.2.2.2.2.2.2 delta sarbash (by decide) (by intro _ h; contradiction) _).mp bank
  have le : m.bank ≤ 30 := mw.1.1.2.1
  change (m.bank : Int) - 0 = delta at e
  omega

theorem exists105 :
    (∃ u, accepted v mode part objected intact yes seq delta xs u) ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  constructor
  · rintro ⟨u,h⟩; exact bounds _ _ _ _ _ _ _ _ _ _ h
  intro limits
  have works := (plan_exact v mode part objected intact yes seq delta).mpr limits
  exact ((BookColumns.compatible ..).mp works (stamp endDate 8 xs) rfl).2

end Obligations.Audit.BookProbate
