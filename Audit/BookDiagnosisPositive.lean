import Audit.BookDiagnosisRequests
import Audit.BookDiagnosisSample105
import Audit.BookGroundScenarios
namespace Obligations.Audit.BookDiagnosis.Positive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open ParagraphSources
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open Origin
variable (t : BookSanctions.Terms String String)
local notation "Q" => ctx t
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase (atCounter t)
local notation "C" => combineSource E (tillBlock (atCounter t)) (tillApart groupCase (atCounter t)) O (tillSource (atCounter t))

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase (atCounter t)))
variable (x : Option Nat) (gap : Option Int)
local notation "A" => withBank BookBankGap.actual gap T
local notation "S" => withTitle limited partialSale provedIV 5 endDate enteredIV accountMinor A
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q x 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 partialSale) both 300 (withIV limited 1500 endDate partialSale provedIV S))))))
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 D



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 500 5 partialSale
local notation "ScopeD" => BookChronology.histories endDate 8

set_option maxHeartbeats 9000000
local notation "OutD" => receive cappedOut 5 partialSale

theorem stable : staticRows Items :=
  all_static limited Q 1500 100 c cappedOut endDate x 40 staff (evidence true) none
    ordinary both 300 5 partialSale provedIV enteredIV accountMinor BookBankGap.actual gap
    K C F (till_last groupCase (atCounter t))

variable (xs ys : Lawsuits String String) (n : Nat)
def test := trial R PlanD TagD ScopeD (Inside.docket endDate 8 xs) sarbash ParagraphReview.paragraphs
def can := Filing.realizes limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items ys ParagraphReview.paragraphs n

theorem reduced : test t part objected intact yes seq x gap xs ↔
    BookGround.audit105 t part objected intact yes seq x gap :=
  Filing.certificate105 limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items xs
    (by decide) (stable t part objected intact yes seq x gap)

theorem faithful : BookDiagnosis.faithful R PlanD TagD ScopeD (Inside.docket endDate 8 xs) :=
  Filing.faithful105 limited OutD 1500 1500 100 endDate 8 500 TermsD Items xs
    (by decide) (stable t part objected intact yes seq x gap)

theorem range : can t part objected intact yes seq x gap ys n ↔
    test t part objected intact yes seq x gap xs ∧
      lo 500 (summaryOf OutD endDate 8 ys) ≤ n ∧ n ≤ hi 500 (summaryOf OutD endDate 8 ys) :=
  Filing.exactRange limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items xs ys
    ParagraphReview.paragraphs (by decide) (stable t part objected intact yes seq x gap)
    (ParagraphReview.covers _) n


variable (qs : List (Lawsuits String String × Nat))

def together := Filing.joint limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items
  ParagraphReview.paragraphs (fun y n => (y,n) ∈ qs)

def compatible := BookEffective.check (qs.map fun u =>
  ((docket OutD endDate 8 500 u.1).history,u.2))

theorem together_iff : together t part objected intact yes seq x gap qs ↔
    BookGround.audit105 t part objected intact yes seq x gap ∧ compatible qs := by
  rw [← reduced t part objected intact yes seq x gap []]
  exact Filing.finite limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items []
    ParagraphReview.paragraphs (by decide) (stable t part objected intact yes seq x gap)
    (ParagraphReview.covers _) qs

end Obligations.Audit.BookDiagnosis.Positive
