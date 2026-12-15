import Audit.BookSourceOrdersAdapt
import Audit.BookSourceOrdersUniform
import Audit.BookDiagnosisPositiveTests
namespace Obligations.Audit.BookSourceOrders
open BookDiagnosis BookDiagnosis.Positive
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


local notation "Hist" => BookChronology.Lawsuits String String
local notation "Worlds" => BookCoherence.World R PlanD (Option SuretyConsistency.FilingBounds)
local notation "Read" => BookCoupled.read limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items

def sheet (read : Hist → Option Nat) :=
  ∃ w : Worlds, (∀ q : Subtype ScopeD × (Paragraph × Unit), q.2.1 ∈ ParagraphReview.paragraphs →
      condition R PlanD TagD ScopeD sarbash q w) ∧
    ∀ y, read y = (Read) w y (.inl .surviving)

local notation "Sheets" => sheet t part objected intact yes seq x gap
variable (ls : Requests (BookChronology.Lawsuits String String))

def oneAnswer := uniform limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items
  ParagraphReview.paragraphs (fun y q => (y,q) ∈ ls)

theorem oneExact : oneAnswer t part objected intact yes seq x gap ls ↔
    ∃ read, Sheets read ∧ fixed ls read := by
  constructor
  · rintro ⟨w,a,h⟩
    refine ⟨fun y => (Read) w y (.inl .surviving),⟨w,a,fun _ => rfl⟩,?_⟩
    rintro ⟨y,q⟩ m
    exact (determination ..).mpr (h y q m)
  rintro ⟨read,⟨w,a,e⟩,g⟩
  refine ⟨w,a,?_⟩
  intro y q m f h
  rw [← e y]
  exact (determination ..).mp (g (y,q) m) f h

theorem branchExact (us : Resolved (BookChronology.Lawsuits String String)) :
    (∃ read, Sheets read ∧ respects us read) ↔ present us = true ∧
      together t part objected intact yes seq x gap (amounts us) := by
  constructor
  · rintro ⟨read,⟨w,a,e⟩,g⟩
    obtain ⟨b,z⟩ := (resolved ..).mp g
    exact ⟨b,w,a,fun y n m => (e y).symm.trans (z y n m)⟩
  rintro ⟨b,w,a,h⟩
  exact ⟨fun y => (Read) w y (.inl .surviving),⟨w,a,fun _ => rfl⟩,(resolved ..).mpr ⟨b,h⟩⟩

theorem stable105 : oneAnswer t part objected intact yes seq x gap ls ↔
    adaptive ls Sheets ∧ ls.all (fun u => consistentAmount u.2) = true := by
  rw [oneExact,stableAmounts]

variable (m : Variant)

def once := ls.all (fun u => coveredAll u.2) && batch m x gap (entries ls)

def each := (branches ls).all fun us => present us && batch m x gap (amounts us)

theorem once105 : once x gap ls m = true ↔ oneAnswer (termsOf m) part objected intact yes seq x gap ls := by
  rw [once,Bool.and_eq_true,batch_iff part objected intact yes seq,oneAnswer,finiteOrders]
  rfl

theorem each105 : each x gap ls m = true ↔ adaptive ls (sheet (termsOf m) part objected intact yes seq x gap) := by
  simp only [each,List.all_eq_true,Bool.and_eq_true,branchSpec,
    batch_iff part objected intact yes seq,adaptive,branchExact]

end Obligations.Audit.BookSourceOrders
