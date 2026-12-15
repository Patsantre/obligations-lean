import Audit.BookDiagnosisInside
import Audit.BookDiagnosisActual
namespace Obligations.Audit.BookDiagnosis.Docket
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
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 0 5 splitSale
local notation "ScopeD" => BookChronology.histories endDate 8

local notation "Failed" => minimal R PlanD TagD ScopeD sarbash
local notation "Cert" => BookGround.certified R PlanD TagD sarbash ScopeD
local notation "FieldsD" => bankFields String String (Block.extend K (FinalValue F))
local notation "BankD" => BookBankGap.actual
set_option maxHeartbeats 9000000

theorem installed (i : Bool) (hm : missing (bankRoot i)) :
    (Items) (bankRoot i) hm = bankItem BankD (some delta) (Block.extend K (FinalValue F)) i :=
  Documents.at_bank limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true) none
    ordinary both 1200 5 splitSale provedIV enteredIV paidIV BankD (some delta) K C F
    (till_last groupCase counter) i hm

theorem initial : Nonempty (Full FieldsD) := by
  have works := (Actual.bounds .author part objected intact yes seq 0).mpr ⟨by decide,by decide⟩
  obtain ⟨w,_⟩ := works.2.2.2.2.2.1
  exact ⟨fun k => w ⟨.inl k,none⟩⟩

theorem minimal105 (r : Profile) :
    minimal R PlanD TagD ScopeD r Bank.pair ↔ delta < 0 ∨ 30 < delta := by
  obtain ⟨base⟩ := initial part objected intact yes seq
  exact (Inside.minimal_iff limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
    TermsD r Items TagD BankD delta (installed mode part objected intact yes seq delta) base).trans
    ((Bank.smallest BankD delta r).symm.trans (Bank.outside delta r))

variable (xs : Lawsuits String String)

theorem trial105 :
    trial R PlanD TagD ScopeD (Inside.docket endDate 8 xs) sarbash ParagraphReview.paragraphs ↔ Cert := by
  constructor
  · intro ok
    have pair := Inside.extract limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
      TermsD sarbash Items TagD xs ok
    have hit := Inside.needed limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0
      TermsD sarbash Items TagD BankD delta (installed mode part objected intact yes seq delta) xs pair
    exact (Actual.bounds ..).mpr ((BookBankGap.actual_range delta).mp
      ((BookBankGap.test_exact BankD delta sarbash).mp hit))
  · intro h
    have sol := (all105 R PlanD TagD ScopeD sarbash ⟨stamp endDate 8 [],rfl⟩).mpr h
    exact (compact ..).mp sol _

end Obligations.Audit.BookDiagnosis.Docket
