import Audit.BookAuthorSourcesChoice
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


open BookAuthorArchive (tailOne tailGroup fee)
local notation "Output" => Full (Block.fields K String String (FinalValue F))
set_option quotPrecheck false
local notation "View" => fun o : Output => fun i : WorkKey => Block.read K o (.inl (.inl (.inr i)))


def verified (o : Output) :=
  BookBankGap.possible BookBankGap.actual gap sarbash (bankAt o) ∧ finalWork mode ((View) o)

theorem workFields (xs : Hist) (o : Output) (h : allFit TermsD xs sarbash Items o) :
    verified mode v part objected intact yes seq gap o ∧ (View) o .court = fee mode := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank at h
  have timing := tailOne (tailOne h)
  have charges := tailOne (tailOne (tailOne timing))
  have actor := tailOne (tailOne (tailOne charges))
  have saleRows := tailOne (tailOne actor)
  have title := tailOne (tailOne (tailOne (tailOne saleRows)))
  obtain ⟨bankOK,tail⟩ := (bank_all_fit TermsD xs sarbash BookBankGap.actual gap o T).mp (tailGroup title)
  have sol := ((Block.fit_all TermsD xs sarbash K C o (closeRows F K (till_last groupCase (atCounter t)))).mp tail).1


  have work := finalExact mode ((View) o) (fun i => sol (.inl (.inl (.inr i))))
  exact ⟨⟨bankOK,work.1⟩,work.2⟩

local notation "Worlds" => BookCoherence.World R PlanD (Option SuretyConsistency.FilingBounds)
local notation "Read" => BookCoupled.read limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items
local notation "Records" => record limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items ParagraphReview.paragraphs
variable (court : Nat) (read : Hist → Option Nat)

def archive :=
  ∃ w : Worlds, (∀ q : Subtype ScopeD × (Paragraph × Unit), q.2.1 ∈ ParagraphReview.paragraphs →
      condition R PlanD TagD ScopeD sarbash q w) ∧
    (∀ y, read y = (Read) w y (.inl .surviving)) ∧
    ∀ y, verified mode v part objected intact yes seq gap ((Read) w y) ∧ (View) ((Read) w y) .court = court

theorem archiveExact : archive mode v part objected intact yes seq x gap court read ↔
    Records read ∧ court = fee mode := by
  have all : ∀ w : Worlds, (∀ q : Subtype ScopeD × (Paragraph × Unit),
      q.2.1 ∈ ParagraphReview.paragraphs → condition R PlanD TagD ScopeD sarbash q w) →
      ∀ y, verified mode v part objected intact yes seq gap ((Read) w y) ∧ (View) ((Read) w y) .court = fee mode := by
    intro w hw y
    apply workFields mode v part objected intact yes seq x gap y
    exact BookAuthorArchive.fromWorld limited OutD 1500 1500 100 endDate 8 500 TermsD sarbash Items
      w (fun u hu i => (hw (⟨u,hu⟩,i) (ParagraphReview.covers _)).2.2) y
  constructor
  · rintro ⟨w,h,e,c⟩
    exact ⟨⟨w,h,e⟩,(c []).2.symm.trans (all w h []).2⟩
  · rintro ⟨⟨w,h,e⟩,rfl⟩
    exact ⟨w,h,e,all w h⟩

end Obligations.Audit.BookAuthorSources
