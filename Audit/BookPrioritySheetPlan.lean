import Audit.BookPrioritySheetBasis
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

def certified := BookGround.certified R PlanD TagD sarbash ScopeD

theorem uniform105 : certified basis ns part objected intact yes seq delta ↔
    BookCoherence.uniform R PlanD TagD sarbash ScopeD :=
  BookGround.full105 limited TermsD 1500 100 1500 cappedOut endDate 8 0 5 splitSale Items TagD sarbash

theorem bounds105 : certified basis ns part objected intact yes seq delta ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  have good := valid ns
  obtain ⟨y,hy⟩ := Block.exists_solution _ _ _ _ good
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have stat := all_static limited Q 1500 100 (contract basis) cappedOut endDate (some 16) 40 staff (evidence true) none
    ordinary both 1200 5 splitSale provedIV enteredIV paidIV BookBankGap.actual (some delta)
    bundle (rows ns) F lastGroup
  have same := Documents.raw_by_docket limited Q TermsD 1500 100 1500 cappedOut endDate 8 0
    5 splitSale Items run before after (by decide) complete_sale.dueNow stat
  have closed := close_exact limited Q TermsD 1500 100 (contract basis) 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) bundle (rows ns) F lastGroup
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    y good (finish_ok part objected intact yes seq) hy
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  rw [uniform105]
  apply same.trans
  rw [all_paragraphs (location limited endDate 8 D)]
  apply closed.trans
  rw [and_iff_right matching.2,and_iff_right allowed]
  change BookBankGap.passes BookBankGap.actual delta = true ↔ _
  exact (BookBankGap.test_exact ..).trans (BookBankGap.actual_range delta)

end Obligations.Audit.BookPrioritySheet
