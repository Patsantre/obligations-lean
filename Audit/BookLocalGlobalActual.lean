import Audit.BookLocalGlobalCriterion
import Audit.BookCoercionGlobal
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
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



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 0 5 splitSale
local notation "ScopeD" => histories endDate 8

def tests105 := localTests R PlanD TagD sarbash ScopeD

theorem range105 : tests105 mode part objected intact yes seq delta ↔
    0 ≤ delta ∧ delta ≤ 30 := by
  unfold tests105
  rw [equivalent]
  exact verified_exact mode part objected intact yes seq delta

theorem author (lo : 0 ≤ delta) (hi : delta ≤ 30) :
    tests105 .author part objected intact yes seq delta :=
  (range105 ..).mpr ⟨lo,hi⟩

theorem jointly (lo : 0 ≤ delta) (hi : delta ≤ 30) :
    JointlyRealizable (registry R PlanD (domain ScopeD sarbash)) ∧
    Compatible (registry R PlanD (domain ScopeD sarbash)) :=
  complete _ _ TagD _ _ ((range105 mode part objected intact yes seq delta).mpr ⟨lo,hi⟩)

end Obligations.Audit.BookLocalGlobal
