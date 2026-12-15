import Audit.BookDiagnosisBank
import Audit.BookLocalGlobalActual
namespace Obligations.Audit.BookDiagnosis.Actual
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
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
variable (mode : Reading)
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource (job mode))

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 0 5 splitSale
local notation "ScopeD" => BookChronology.histories endDate 8

local notation "Failed" => minimal R PlanD TagD ScopeD sarbash
local notation "Cert" => BookGround.certified R PlanD TagD sarbash ScopeD

theorem bounds : Cert ↔ 0 ≤ delta ∧ delta ≤ 30 :=
  BookCoercion.verified_exact mode part objected intact yes seq delta

theorem failure105 :
    (∃ g : Group, g.length ≤ 105 ∧ Failed g) ↔ delta < 0 ∨ 30 < delta := by
  rw [← diagnosis105 R PlanD TagD ScopeD sarbash ⟨stamp endDate 8 [],rfl⟩,bounds]
  omega

theorem bankComparison :
    (∃ g : Group, g.length ≤ 105 ∧ Failed g) ↔
    minimal (BookBankGap.refs BookBankGap.actual) (BookBankGap.plan BookBankGap.actual (some delta))
      Bank.mark (Bank.scopeOf BookBankGap.actual) sarbash Bank.pair := by
  rw [failure105,Bank.outside]

theorem sample105 :
    ∃ xs, faithful R PlanD TagD ScopeD xs ∧
      (trial R PlanD TagD ScopeD xs sarbash ParagraphReview.paragraphs ↔ 0 ≤ delta ∧ delta ≤ 30) := by
  obtain ⟨xs,h⟩ := simultaneous R PlanD TagD ScopeD
  exact ⟨xs,h,(h _ _).trans ((all105 R PlanD TagD ScopeD sarbash
    ⟨stamp endDate 8 [],rfl⟩).trans (bounds ..))⟩


theorem covered105 :
    ∃ xs, faithful R PlanD TagD ScopeD xs ∧
      (∀ a : Paragraph, ∃ q ∈ xs, (R q.2).number = a) ∧
      (trial R PlanD TagD ScopeD xs sarbash ParagraphReview.paragraphs ↔ 0 ≤ delta ∧ delta ≤ 30) := by
  obtain ⟨xs,h⟩ := simultaneous R PlanD TagD ScopeD
  let base : Subtype (BookChronology.histories (Id := String) (Party := String) endDate 8) := ⟨stamp endDate 8 [],rfl⟩
  let seed := ParagraphReview.paragraphs.map (fun a => (base,(a,())))
  have all := sufficient R PlanD TagD ScopeD xs h (seed ++ xs)
    (fun q m => (BookJointChoice.mem_cat ..).mpr (.inr m))
  refine ⟨_,all,?_,(all _ _).trans ((all105 R PlanD TagD ScopeD sarbash
    ⟨base.val,base.property⟩).trans (bounds ..))⟩
  intro a
  exact ⟨(base,(a,())),(BookJointChoice.mem_cat ..).mpr
    (.inl (List.mem_map_of_mem (fun a : Paragraph => (base,(a,()))) (ParagraphReview.covers a))),rfl⟩

end Obligations.Audit.BookDiagnosis.Actual
