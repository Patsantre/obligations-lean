import Audit.BookDiagnosisScreen
import Audit.BookDiagnosisGroups
import Audit.BookDiagnosisDocket
namespace Obligations.Audit.BookDiagnosis.Result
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
local notation "Items" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "TermsD" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest TermsD Items
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D



local notation "PlanD" => BookColumns.plan R W
local notation "TagD" => BookFill.Documents.docketKey cappedOut endDate 8 0 5 splitSale
local notation "ScopeD" => BookChronology.histories endDate 8

local notation "Failed" => minimal R PlanD TagD ScopeD sarbash
local notation "Cert" => BookGround.certified R PlanD TagD sarbash ScopeD
local notation "FieldsD" => bankFields String String (Block.extend K (FinalValue F))
local notation "BankD" => BookBankGap.actual
set_option maxHeartbeats 9000000
local notation "A0" => withBank BookBankGap.actual (some 0) T
local notation "S0" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A0
local notation "Old" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S0))))))
local notation "Sol" => BookDiagnosis.possible R PlanD TagD ScopeD sarbash
variable (xs : Lawsuits String String) (group : Group)

theorem allGroups :
    (trial R PlanD TagD ScopeD (Inside.docket endDate 8 xs) sarbash group ↔ Sol group) ∧
    (Sol group ↔ (Sub Bank.pair group → 0 ≤ delta ∧ delta ≤ 30)) := by
  have test := Groups.criterion limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8
    TermsD sarbash Items TagD BankD delta Old
    (Docket.installed mode part objected intact yes seq delta)
    (Documents.isolated limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true) none
      ordinary both 1200 5 splitSale provedIV enteredIV paidIV BankD (some 0) K C F (till_last groupCase counter))
    (BookClaimFrameRows.outsideSame limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true) none
      ordinary both 1200 5 splitSale provedIV enteredIV paidIV BankD (some 0) K C F (till_last groupCase counter)
      BankD (some delta))
    (Nat.le_refl _)
    (all_static limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true) none
      ordinary both 1200 5 splitSale provedIV enteredIV paidIV BankD (some 0) K C F (till_last groupCase counter))
    ((Actual.bounds mode part objected intact yes seq 0).mpr ⟨by decide,by decide⟩)
    (fun ok => (Actual.bounds mode part objected intact yes seq delta).mpr
      ((BookBankGap.actual_range delta).mp ((BookBankGap.test_exact BankD delta sarbash).mp ok))) xs group
  rw [BookBankGap.test_exact BankD delta sarbash,BookBankGap.actual_range] at test
  exact test

theorem onlyConflict (bad : Failed group) :
    Sub Bank.pair group ∧ Sub group Bank.pair ∧ (delta < 0 ∨ 30 < delta) := by
  have neg := fun h => bad.1 ((allGroups mode part objected intact yes seq delta [] group).2.mpr h)
  have inc : Sub Bank.pair group := Classical.byContradiction (fun h => neg (fun k => False.elim (h k)))
  have out : delta < 0 ∨ 30 < delta := by
    have notok : ¬ (0 ≤ delta ∧ delta ≤ 30) := fun h => neg (fun _ => h)
    omega
  refine ⟨inc,?_,out⟩
  intro n m
  apply Classical.byContradiction
  intro off
  obtain ⟨w,h⟩ := bad.2 n m
  have fail := (Docket.minimal105 mode part objected intact yes seq delta sarbash).mpr out
  exact fail.1 ⟨w,fun q e => h q (inc _ e) (fun eq => off (eq ▸ e))⟩

theorem executable :
    (screen delta group = true ↔ trial R PlanD TagD ScopeD (Inside.docket endDate 8 xs) sarbash group) ∧
    (screen delta group = true ↔ Sol group) := by
  obtain ⟨sample,full⟩ := allGroups mode part objected intact yes seq delta xs group
  exact ⟨(screen_iff ..).trans (sample.trans full).symm,(screen_iff ..).trans full.symm⟩

theorem certificate :
    screen delta ParagraphReview.paragraphs = true ↔ Cert :=
  ((executable mode part objected intact yes seq delta [] ParagraphReview.paragraphs).1).trans
    (Docket.trial105 mode part objected intact yes seq delta [])

end Obligations.Audit.BookDiagnosis.Result
