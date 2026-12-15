import Audit.BookLedgerValid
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

theorem readyCase : Block.valid terms₀ sarbash K C := by
  have work := (BookWitness.reading_works mode false false false false .simultaneous 0).mpr (by decide)
  have v := work.1 (stamp endDate 8 []) rfl
  have extra := (valid_whole _ _ _ _ _ _ _ _ _ _ _ (Nat.le_refl 1500)).mp v
  have h := (ready_iff _ _ _ _ _ _ _ _ _ _ _ _).mp extra
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank at h
  repeat' replace h := readyOne h
  exact validPart _ _ (readyGroup (readyGroup h))

theorem back_same (d : Int) (ys : Lawsuits String String) (o u : O₀)
    (l : accepted mode part objected intact yes seq delta xs o)
    (r : accepted mode part objected intact yes seq d ys u) :
    (K).read o = (K).read u ∧
    endAt part objected intact yes seq o = endAt part objected intact yes seq u := by
  obtain ⟨_,w,z,f,g⟩ := extract mode part objected intact yes seq delta xs o l
  obtain ⟨_,w',z',f',g'⟩ := extract mode part objected intact yes seq d ys u r
  have e := final_unique F terms₀ sarbash (final_valid F terms₀ sarbash
    (finish_ok part objected intact yes seq)) z z' f f'
  refine ⟨Block.unique terms₀ sarbash K C (readyCase mode) _ _ w w',?_⟩
  exact (funext g).trans (e.trans (funext g').symm)

end Obligations.Audit.BookLedger
