import Audit.BookPrioritySheetTransfer
namespace Obligations.Audit.BookPrioritySheet
open BookChoiceGroups
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open Composition Paragraphs ParagraphSources RegistryIdentity
variable (basis : Basis)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (ns : BookChoiceGroups.Case) (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
local notation "Q" => ctx policy
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add bundle (rows ns) (closeRows F bundle lastGroup)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "OutD" => receive cappedOut 5 splitSale
local notation "Items" => (plus limited 1500 100 (contract basis) (withCharges limited Q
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

open PartialPerformanceConsistency

theorem checkedRows (xs : Hist) (o : Output)
    (ok : checkedSheet basis ns part objected intact yes seq delta xs o) :
    bothRows basis ns part objected intact yes seq o := by
  unfold checkedSheet BookReadings.registry at ok
  rw [RegistryIdentity.exact,BookColumns.joint,whole_exact,fits_iff] at ok
  exact fields basis ns part objected intact yes seq delta xs o ok.2

variable (l : Limits) (f : File) (g : Option Pick) (a : Account)
variable (y : Option Outcome) (z : Option Positions)
def recordOK (o : Output) :=
  o (.inl .credit) = some 1000 ∧
  (Witness (BookPriority.general partialOffer BookPriority.check311) (question basis) y ∧
    y.getD .outside311 = o (.inr none)) ∧
  (valid l .sarbash part z ∧
    z = if appliesAccord l then some (o (finalColumn .accord)) else none) ∧
  report ns part objected intact yes seq f g a (Block.read bundle o)

theorem recordExact (o : Output) (h : bothRows basis ns part objected intact yes seq o)
    (range : 0 ≤ delta ∧ delta ≤ 30) :
    recordOK basis ns part objected intact yes seq l f g a y z o ↔
      y = answer basis ∧ z = result l .sarbash part ∧ g = selected ns ∧
      f.claimForCorrection = true ∧ a = account f := by
  have e := shape .sarbash part _ h.2.2.2
  rw [recordOK,and_iff_right h.1,paymentExact _ _ h.2.1,accordExact,
    reportExact _ _ _ _ _ _ delta _ _ _ _ h.2.2.1 range]
  change (o (finalColumn .accord) : Positions) = timeline .sarbash part at e
  rw [e]
  simp only [result,and_self]

def supports (sheets : Hist → Output) :=
  certified basis ns part objected intact yes seq delta ∧
  ∀ xs, checkedSheet basis ns part objected intact yes seq delta xs (sheets xs) ∧
    recordOK basis ns part objected intact yes seq l f g a y z (sheets xs)

theorem supportRead (sheets : Hist → Output)
    (h : supports basis ns part objected intact yes seq delta l f g a y z sheets) :
    (0 ≤ delta ∧ delta ≤ 30) ∧ y = answer basis ∧ z = result l .sarbash part ∧
    g = selected ns ∧ f.claimForCorrection = true ∧ a = account f := by
  have r := (bounds105 ..).mp h.1
  exact ⟨r,(recordExact basis ns part objected intact yes seq delta l f g a y z _
    (checkedRows _ _ _ _ _ _ _ _ [] _ (h.2 []).1) r).mp (h.2 []).2⟩

end Obligations.Audit.BookPrioritySheet
