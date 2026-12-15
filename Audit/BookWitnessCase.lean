import Audit.BookWitnessAll
import Audit.BookCoercionGlobal
namespace Obligations.Audit.BookWitness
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
def verified := clean limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
  terms₀ sarbash Supply₀

theorem reading_works : works R (BookColumns.plan R W) (histories endDate 8) sarbash ↔
    0 ≤ delta ∧ delta ≤ 30 := by
  have stable : staticRows Supply₀ := by
    exact all_static limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true)
      none ordinary both 1200 5 splitSale provedIV enteredIV paidIV BookBankGap.actual (some delta)
      K C F (till_last groupCase counter)
  have fromFile := Documents.raw_by_docket limited Q terms₀ 1500 100 1500 cappedOut
    endDate 8 0 5 splitSale Supply₀ limited_run.1 limited_run.2.1 limited_run.2.2.1
    (by decide) (by rfl) stable
  have cert := BookGround.full105 limited terms₀ 1500 100 1500 cappedOut endDate 8 0
    5 splitSale Supply₀ (Documents.docketKey cappedOut endDate 8 0 5 splitSale) sarbash
  exact (cert.trans fromFile).symm.trans (BookCoercion.verified_exact mode part objected intact yes seq delta)

theorem perReading (low : 0 ≤ delta) (high : delta ≤ 30) :
    verified mode part objected intact yes seq delta :=
  clean_of_works limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
    terms₀ sarbash Supply₀
    ((reading_works mode part objected intact yes seq delta).mpr ⟨low,high⟩)

theorem sarbash105 (low : 0 ≤ delta) (high : delta ≤ 30) :
    verified .author part objected intact yes seq delta :=
  perReading .author part objected intact yes seq delta low high

end Obligations.Audit.BookWitness
