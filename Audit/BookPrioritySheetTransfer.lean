import Audit.BookPrioritySheetFields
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
def checkedSheet (xs : Hist) (o : Output) :=
  ∃ localRows, Witness (registry R PlanD (fun _ => True))
    (assess (stamp endDate 8 xs) sarbash) (o,localRows)

theorem original (sheets : Hist → Output)
    (h : writes basis ns part objected intact yes seq delta sheets) (xs : Hist) :
    checkedSheet basis ns part objected intact yes seq delta xs (sheets xs) := by
  obtain ⟨w,ok,e⟩ := h
  rw [← e xs]
  unfold checkedSheet BookReadings.registry
  rw [RegistryIdentity.exact]
  intro j _
  obtain ⟨x,_,v,fit⟩ := BookEffective.oneSlot limited OutD 1500 1500 100 endDate 8 0
    TermsD sarbash Items w xs (ok (stamp endDate 8 xs) rfl) j
  refine ⟨x,v,?_⟩
  intro i eq _
  subst j
  exact fit

theorem samePayment (other : Basis) (eq : answer basis = answer other) (x : Outcome)
    (h : Witness partialOffer (question basis) x) : Witness partialOffer (question other) x := by
  obtain ⟨y,w⟩ := partialOffer_realizable (question other) (clock limited 0 1500)
  have e := ((paymentExact basis x h _).mpr rfl).2.symm.trans
    ((paymentExact other y w _).mpr eq).2
  exact e.symm ▸ w

theorem transfer (other : Basis) (ys : BookChoiceGroups.Case)
    (pay : answer basis = answer other) (menu : ns.menu = ys.menu)
    (actor : ns.person = ys.person) (choice : selected ns = selected ys)
    (xs : Hist) (o : Output)
    (ok : checkedSheet basis ns part objected intact yes seq delta xs o) :
    checkedSheet other ys part objected intact yes seq delta xs o := by
  unfold checkedSheet at ok ⊢
  rw [sameSource ns ys menu actor choice] at ok
  rw [seven_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)] at ok ⊢
  exact ⟨ok.1,samePayment basis other pay _ ok.2.1,ok.2.2⟩

end Obligations.Audit.BookPrioritySheet
