import Audit.BookDocumentPlan
namespace Obligations.Audit.BookFill.ChargeTests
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
local notation "U" => combineSource J (workBlock String) (workApart groupCase) Y (workSource repair)

local notation "E" => exchangeBundle groupCase
local notation "O" => combineSource Z (exchangeBlock String) (exchangeApart groupCase) U (exchangeSource returned)
local notation "K" => tillBundle groupCase counter
local notation "C" => combineSource E (tillBlock counter) (tillApart groupCase counter) O (tillSource counter)

open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
open Documents
variable (file : BookBankGap.Case) (gap : Option Int)
local notation "F" => finish true true true true Sequence.deathFirst
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
local notation "A" => withBank file gap T
local notation "S" => withTitle limited partialSale provedIV 5 endDate enteredIV accountMinor A
local notation "Cells" => (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 partialSale) both 300 (withIV limited 1500 endDate partialSale provedIV S))))))
local notation "Terms0" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "D" => rest Terms0 Cells
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 D
open Identity
variable (h : bankOK file gap = true)

noncomputable def planned : Identity.Case String String sarbash :=
  Documents.make limited Q Terms0 1500 100 1500 cappedOut endDate 8 500 5 partialSale Cells
    limited_run.1 limited_run.2.1 limited_run.2.2.1 (by decide) minor.dueNow
    (all_static limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true) none ordinary both 300 5
      partialSale provedIV enteredIV accountMinor file gap K C F (till_last groupCase counter)) ((independent_bank file gap).mpr h)

theorem planned_exact : Describes (planned file gap h) ⟨some 16,file,gap⟩ :=
  from_rows limited Q Terms0 1500 100 c 1500 cappedOut endDate 8 500 (some 16) 40 staff (evidence true)
    none ordinary both 300 5 partialSale provedIV enteredIV accountMinor file gap K C F (till_last groupCase counter)
    limited_run.2.1 limited_run.2.2.1 (by decide) minor ((independent_bank file gap).mpr h) limited_run.1

theorem fee_input :
    query (planned file gap h) [] bank22 = ⟨bank22,PUnit.unit,BookBankGap.charges file⟩ := by
  have two : installed limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 Terms0 Cells bank22 =
      bankItem file gap (Block.extend K (FinalValue F)) true :=
    (lookup limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 Terms0 Cells bank22 (by rfl)).trans
      (at_bank limited Q 1500 100 c cappedOut endDate (some 16) 40 staff (evidence true) none ordinary both 300 5
      partialSale provedIV enteredIV accountMinor file gap K C F (till_last groupCase counter) true (by rfl))
  exact congrArg (fun t => (⟨bank22,t.src.args,input t Terms0 [] sarbash⟩ : Question)) two

theorem penalty_input :
    query (planned file gap h) [] relief =
      ⟨relief,PUnit.unit,⟨(Q).terms.court,(Q).interest.cut,(Q).interest.knownThrough,BookReadings.select relief PUnit.unit sarbash Terms0⟩⟩ := by
  have eq := lookup limited (receive cappedOut 5 partialSale) 1500 1500 100 endDate 8 500 Terms0 Cells relief (by rfl)
  have selected : (Cells) relief wantReview.1.1.1 = reviewItem limited Q
      (resultKind (actorKind String String (saleKind (successorValue String String
        (titleType String String (bankType (Block.extend K (FinalValue F)))))))) := by
    simp only [plus,withCharges,add,dif_neg wantReview.1.1.2,dif_neg wantReview.1.2,dif_neg wantReview.2,dif_pos rfl,dif_pos True.intro]
  exact congrArg (fun t => (⟨relief,t.src.args,input t Terms0 [] sarbash⟩ : Question)) (eq.trans selected)

end Obligations.Audit.BookFill.ChargeTests
