import Audit.BookNamedBondReplace
namespace Obligations.Audit.BookNamedBond
open BookPrioritySheet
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
variable (paper : Paper)
local notation "Alt" => replace _ Items paper
local notation "AltD" => rest TermsD Alt
local notation "AltR" => refsAt (location limited endDate 8 AltD)
local notation "AltW" => whole limited OutD 1500 1500 100 endDate 8 0 AltD

theorem columns (xs : Hist) (o : Output) (h : allFit TermsD xs sarbash Items o) :
    amounts _ o := by
  unfold plus withCharges withOffset withActor withBond at h
  have timing := tailOne (tailOne h)
  have charges := tailOne (tailOne (tailOne timing))
  have actor := tailOne (tailOne (tailOne charges))
  have bond := (add_fits (need := afterActor) bondRoot _ _ TermsD xs sarbash
    wantBond (leader_root bondRoot) o).mp actor
  obtain ⟨y,w,g⟩ := bond.1
  have a : o (.inl .credit) =
      (collectible limited y.result).toOption.map (min limited.suretyPayment.amount) :=
    g (.inl .credit) _ rfl
  have b : o (.inl .closing) =
      (collectible limited y.result).toOption.map (fun d => d - min limited.suretyPayment.amount d) :=
    g (.inl .closing) _ rfl
  rw [bond_result limited ordinary w] at a b
  exact ⟨a,b⟩

def replay (xs : Hist) (o : Output) :=
  ∃ localRows, Witness (BookReadings.registry AltR (BookColumns.plan AltR AltW) (fun _ => True))
    (assess (stamp endDate 8 xs) sarbash) (o,localRows)

theorem replayExact (xs : Hist) (o : Output)
    (ok : checkedSheet basis ns part objected intact yes seq delta xs o) :
    replay basis ns part objected intact yes seq delta paper xs o ↔ amount paper = .ok 1500 := by
  unfold checkedSheet BookReadings.registry at ok
  rw [RegistryIdentity.exact,BookColumns.joint,whole_exact,fits_iff] at ok
  unfold replay BookReadings.registry
  rw [RegistryIdentity.exact,BookColumns.joint,whole_exact,fits_iff,and_iff_right ok.1]
  exact replaceFit _ TermsD xs o Items ok.2 (columns _ _ _ _ _ _ _ _ xs o ok.2) paper

def consistent (xs : Hist) (o : Output) :=
  BookParties.right BookNamedBond.original ⟨"К","Д",.perform (.obtain "П")⟩ ∧
  (∀ who what, ¬ BookParties.right BookNamedBond.original ⟨who,"П",what⟩) ∧
  linked paper ∧ replay basis ns part objected intact yes seq delta paper xs o ∧
  claim paper = .ok (some ⟨"П","К",.perform 1500⟩)

theorem consistentExact (xs : Hist) (o : Output)
    (ok : checkedSheet basis ns part objected intact yes seq delta xs o) :
    consistent basis ns part objected intact yes seq delta paper xs o ↔ usable paper = true := by
  rw [consistent,replayExact _ _ _ _ _ _ _ _ _ _ _ ok]
  constructor
  · exact fun h => (usableExact paper).mpr ⟨h.2.2.1,h.2.2.2.1⟩
  intro h
  have yes := (usableExact paper).mp h
  exact ⟨separate.1,separate.2,yes.1,yes.2,funded _ h⟩

end Obligations.Audit.BookNamedBond
