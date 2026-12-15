import Audit.BookAuthorSourcesFields
namespace Obligations.Audit.BookAuthorSources
open BookSharedSources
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
variable (mode : BookCoercion.Reading) (v : Variant)
local notation "t" => termsOf v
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (BookCoercion.job mode))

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


open BookSourceOrders
open BookAuthorArchive (fee)
local notation "Sheets" => archive mode v part objected intact yes seq x gap (fee mode)
local notation "Records" => record limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items ParagraphReview.paragraphs

theorem plain (read : Hist → Option Nat) : Sheets read ↔ Records read := by
  rw [archiveExact]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

theorem defaultSheet (read : Hist → Option Nat) :
    archive .author v part objected intact yes seq x gap 0 read ↔
      sheet (termsOf v) part objected intact yes seq x gap read :=
  plain .author v part objected intact yes seq x gap read

theorem branch (us : Resolved (BookChronology.Lawsuits String String)) :
    (∃ read, Sheets read ∧ respects us read) ↔ present us = true ∧ batch v x gap (amounts us) = true := by
  have stat := rows mode v part objected intact yes seq x gap
  have crit := Filing.finite limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items []
    ParagraphReview.paragraphs (by decide) stat (ParagraphReview.covers _) (amounts us)
  erw [Filing.certificate105 limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items []
    (by decide) stat, ← certificate mode v part objected intact yes seq x gap] at crit
  rw [batch,Bool.and_eq_true]
  constructor
  · rintro ⟨read,h,g⟩
    obtain ⟨w,a,e⟩ := (plain ..).mp h
    obtain ⟨b,z⟩ := (resolved ..).mp g
    exact ⟨b,crit.mp ⟨w,a,fun y n m => (e y).symm.trans (z y n m)⟩⟩
  rintro ⟨b,h⟩
  obtain ⟨w,a,h⟩ := crit.mpr h
  exact ⟨fun y => BookCoupled.read limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items w y
    (.inl .surviving),(plain ..).mpr ⟨w,a,fun _ => rfl⟩,(resolved ..).mpr ⟨b,h⟩⟩

variable (ls : Requests (BookChronology.Lawsuits String String))

theorem each105 : each x gap ls v = true ↔ adaptive ls Sheets := by
  simp only [each,List.all_eq_true,Bool.and_eq_true,branchSpec,adaptive,branch]

theorem once105 : once x gap ls v = true ↔ ∃ read, Sheets read ∧ fixed ls read := by
  rw [stableAmounts, ← each105,BookSourceOrders.once105 part objected intact yes seq,
    BookSourceOrders.stable105, BookSourceOrders.each105 part objected intact yes seq]

end Obligations.Audit.BookAuthorSources
