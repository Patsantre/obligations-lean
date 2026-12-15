import Audit.BookAuthorSourcesOrders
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


open BookAuthorArchive (fee)
variable {Key : Type} [DecidableEq Key]
variable (rs : List (Row (BookChronology.Lawsuits String String) Key)) (m : Mode)
local notation "Sheets" => archive mode v part objected intact yes seq x gap
local notation "Records" => record limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items ParagraphReview.paragraphs

theorem fixedFee (court : Nat) : supported rs m (Sheets court) ↔
    supported rs m Records ∧ court = fee mode := by
  constructor
  · rintro ⟨ex,h⟩
    refine ⟨⟨ex,?_⟩,?_⟩
    · intro f hf
      obtain ⟨y,hy,e⟩ := h f hf
      exact ⟨y,((archiveExact ..).mp hy).1,e⟩
    · obtain ⟨f,hf⟩ := ex
      obtain ⟨y,hy,_⟩ := h f hf
      exact ((archiveExact ..).mp hy).2
  rintro ⟨⟨ex,h⟩,rfl⟩
  refine ⟨ex,?_⟩
  intro f hf
  obtain ⟨y,hy,e⟩ := h f hf
  exact ⟨y,(plain ..).mpr hy,e⟩

def testCourt (court : Nat) :=
  (outcome v x gap rs m == 3) && court == fee mode

theorem exact105 (court : Nat) : testCourt mode v x gap rs m court = true ↔
    supported rs m (Sheets court) := by
  rw [testCourt,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,fixedFee,BookSharedSources.screen,
    optimized,certificate mode v part objected intact yes seq x gap]
  exact and_congr (joint105 limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items rs m
    (by decide) (rows mode v part objected intact yes seq x gap)).symm Iff.rfl

theorem after105 (court : Nat) : testCourt mode v x gap rs .after court = true ↔
    (∃ f, valid rs f) ∧ ∀ f, valid rs f → ∃ read, Sheets court read ∧
      BookSharedSources.stable rs read f := by
  rw [exact105 mode v part objected intact yes seq,BookSharedSources.later]

theorem before105 (court : Nat) : testCourt mode v x gap rs .before court = true ↔
    (∃ f, valid rs f) ∧ ∃ read, Sheets court read ∧ ∀ f, valid rs f →
      BookSharedSources.stable rs read f := by
  rw [exact105 mode v part objected intact yes seq,BookSharedSources.earlier]

theorem author105 : supported rs m (archive .author v part objected intact yes seq x gap 0) ↔
    outcome v x gap rs m = 3 := by
  rw [← exact105,testCourt,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

end Obligations.Audit.BookAuthorSources
