import Audit.BookRemedyRegisterBalance
namespace Obligations.Audit.BookRemedyRegister
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open Composition Paragraphs ParagraphSources RegistryIdentity
open BookPaymentLiabilityTests (c)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (ns : Mail) (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
local notation "Q" => ctx policy
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add bundle (rows ns) (closeRows F bundle lastGroup)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "OutD" => receive cappedOut 5 splitSale
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary OutD both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited OutD 1500 1500 100 endDate 8 0 D
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => BookChronology.histories endDate 8
local notation "TagD" => Documents.docketKey cappedOut endDate 8 0 5 splitSale
local notation "Hist" => BookChronology.Lawsuits String String

open BookAuthorArchive (tailOne tailGroup)
open BookRemedies
local notation "Output" => Full (Block.fields bundle String String (FinalValue F))
local notation "Worlds" => BookCoherence.World R PlanD (Option SuretyConsistency.FilingBounds)
local notation "Read" => BookCoupled.read limited OutD 1500 1500 100 endDate 8 0 TermsD sarbash Items
local notation "OK" => fun w => ∀ b, ScopeD b → ∀ i, BookCoherence.answers R PlanD TagD sarbash b i w
local notation "Ans" => fun w xs => Block.read bundle ((Read) w xs)

theorem fields (xs : Hist) (o : Output) (h : allFit TermsD xs sarbash Items o) :
    bundle.solved TermsD sarbash (rows ns) (Block.read bundle o) := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank at h
  have timing := tailOne (tailOne h)
  have charges := tailOne (tailOne (tailOne timing))
  have actor := tailOne (tailOne (tailOne charges))
  have saleRows := tailOne (tailOne actor)
  have title := tailOne (tailOne (tailOne (tailOne saleRows)))
  have tail := ((bank_all_fit TermsD xs sarbash BookBankGap.actual (some delta) o T).mp (tailGroup title)).2
  exact ((Block.fit_all TermsD xs sarbash bundle (rows ns) o (closeRows F bundle lastGroup)).mp tail).1

theorem fromArchive (w : Worlds) (ok : (OK) w) (xs : Hist) :
    bundle.solved TermsD sarbash (rows ns) ((Ans) w xs) :=
  fields ns part objected intact yes seq delta xs _
    (BookAuthorArchive.fromWorld limited OutD 1500 1500 100 endDate 8 0 TermsD sarbash Items w ok xs)

variable (f : File) (g : Option Goods) (a : Account)

def report (x : bundle.values) :=
  view x .choice = g ∧ BookRemedyRegister.later f (view x .substitute) a ∧
    compatible part objected intact yes seq x ∧
    ∀ item, g = some item →
      (∀ rest, required .defective (ns ++ rest) = some item) ∧
      ∀ p d y, BookParties.right (BookParties.version "продавец" (.perform item)
        "покупатель" (by decide)) ⟨p,d,.perform y⟩ ↔ p = "покупатель" ∧ d = "продавец" ∧ y = item

def archive :=
  certified ns part objected intact yes seq delta ∧
    ∃ w : Worlds, (OK) w ∧ ∀ xs : Hist, report ns part objected intact yes seq f g a ((Ans) w xs)

theorem reportExact (x : bundle.values) (hx : bundle.solved TermsD sarbash (rows ns) x)
    (hδ : 0 ≤ delta ∧ delta ≤ 30) :
    report ns part objected intact yes seq f g a x ↔
    g = required .defective ns ∧ f.claimForCorrection = true ∧ a = account f := by
  have good := solved ns x hx
  have e := (read ns TermsD sarbash _ good).1
  have l := laterExact f (view x .substitute) a (good .substitute)
  constructor
  · exact fun h => ⟨h.1.symm.trans e,l.mp h.2.1⟩
  · rintro ⟨eq,rest⟩
    exact ⟨e.trans eq.symm,l.mpr rest,
      sameData part objected intact yes seq delta ns x hx hδ.1 hδ.2,
      fun item he => attached ns _ (good .choice) item (e.trans (eq.symm.trans he))⟩

theorem exact105 : archive ns part objected intact yes seq delta f g a ↔
    (0 ≤ delta ∧ delta ≤ 30) ∧ g = required .defective ns ∧
      f.claimForCorrection = true ∧ a = account f := by
  constructor
  · rintro ⟨cert,w,ok,rep⟩
    have bank := (bounds105 ..).mp cert
    exact ⟨bank,(reportExact ns part objected intact yes seq delta f g a _
      (fromArchive ns part objected intact yes seq delta w ok []) bank).mp (rep [])⟩
  rintro ⟨bank,rest⟩
  have cert := (bounds105 ns part objected intact yes seq delta).mpr bank
  obtain ⟨w,ok⟩ := ((uniform105 ..).mp cert).2
  exact ⟨cert,w,ok,fun xs => (reportExact ns part objected intact yes seq delta f g a _
    (fromArchive ns part objected intact yes seq delta w ok xs) bank).mpr rest⟩

end Obligations.Audit.BookRemedyRegister
