import Audit.BookPrioritySheetPlan
import Audit.BookPrioritySheetAccord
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
def bothRows (o : Output) :=
  o (.inl .credit) = some 1000 ∧
  Witness partialOffer (question basis) (o (.inr none)) ∧
  bundle.solved TermsD sarbash (rows ns) (Block.read bundle o) ∧
  Witness AccordDischargeConsistency.model (BookExit.template .sarbash part)
    (o (finalColumn .accord))

theorem fields (xs : Hist) (o : Output) (h : allFit TermsD xs sarbash Items o) :
    bothRows basis ns part objected intact yes seq o := by
  unfold plus withCharges withOffset withActor withBond withIV withTitle withBank at h
  have first := (add_fits (need := missing) refusalRoot _ _ TermsD xs sarbash
    rfl (leader_root refusalRoot) o).mp h
  have pay := (refusal_iff limited 1500 (contract basis) TermsD xs sarbash o).mp first.1
  have timing := tailOne (tailOne h)
  have charges := tailOne (tailOne (tailOne timing))
  have actor := tailOne (tailOne (tailOne charges))
  have saleRows := tailOne (tailOne actor)
  have title := tailOne (tailOne (tailOne (tailOne saleRows)))
  have tail := ((bank_all_fit TermsD xs sarbash BookBankGap.actual (some delta) o T).mp (tailGroup title)).2
  have block := (Block.fit_all TermsD xs sarbash bundle (rows ns) o (closeRows F bundle lastGroup)).mp tail
  refine ⟨pay.1,pay.2,block.1,?_⟩
  have cell := block.2 _ (lastGroup.inside .accord) (final_root .accord)
  unfold closeRows at cell
  rw [inserted finalRoot _ _ final_distinct] at cell
  obtain ⟨v,w,agrees⟩ := cell
  have e : o (finalColumn .accord) = v := agrees (finalColumn .accord) v (by
    change finalLine F bundle .accord v (finalColumn .accord) = some v
    simp [finalLine,finalColumn,freeColumn,finalView])
  rw [e]
  exact w

def writes (sheets : Hist → Output) :=
  ∃ w : Worlds, (OK) w ∧ ∀ xs, (Read) w xs = sheets xs

theorem readAll (sheets : Hist → Output)
    (h : writes basis ns part objected intact yes seq delta sheets) (xs : Hist) :
    bothRows basis ns part objected intact yes seq (sheets xs) := by
  obtain ⟨w,ok,e⟩ := h
  rw [← e xs]
  exact fields basis ns part objected intact yes seq delta xs _
    (BookAuthorArchive.fromWorld limited OutD 1500 1500 100 endDate 8 0 TermsD sarbash Items w ok xs)

theorem writeAll (ok : certified basis ns part objected intact yes seq delta) :
    ∃ sheets, writes basis ns part objected intact yes seq delta sheets := by
  obtain ⟨w,h⟩ := ((uniform105 ..).mp ok).2
  exact ⟨(Read) w,w,h,fun _ => rfl⟩

end Obligations.Audit.BookPrioritySheet
