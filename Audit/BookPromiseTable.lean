import Audit.BookPromiseLinked
namespace Obligations.Audit.BookPromise
open BookDischarge
open BookWarning
open BookSubrogation
open BookGuarantor
open BookForfeit
open BookAccessory
open BookSynallagma
open BookTrigger
open BookLodgeTrace
open BookPriorityClaim
open BookLossShare
open BookDefence
open BookDemand
open BookJointBasis
open BookMatrix
open BookStart
open BookSlot
open BookImpute
open BookQueue
open BookLiving
open BookYield
open BookFX
open BookSite
open BookEarly
open BookPayer Consistency.Composition
open BookReceipt
open BookTerms
open BookRanks
open BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx BookSanctionTests.policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource BookFill.ChargeTests.invoice true 50)

open BookCashContractTests (j)
local notation "M" => successionBlock String
local notation "N" => combineSource G (pathBlock String) (pathApart String) H (pathRows continued BookFill.ChargeTests.invoice j)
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
local notation "F" => BookFill.ChargeTests.finish part objected intact yes seq
local notation "T" => Block.add K C (closeRows F K (till_last groupCase counter))
variable (delta : Int)
local notation "A" => withBank BookBankGap.actual (some delta) T
local notation "S" => withTitle limited splitSale provedIV 5 endDate enteredIV paidIV A
local notation "D" => rest (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) (plus limited 1500 100 c (withCharges limited Q
  (withOffset Q (some 16) 40 (withActor Q staff (evidence true) none
    (withBond limited ordinary (receive cappedOut 5 splitSale) both 1200 (withIV limited 1500 endDate splitSale provedIV S))))))
local notation "R" => refsAt (location limited endDate 8 D)
local notation "W" => whole limited (receive cappedOut 5 splitSale) 1500 1500 100 endDate 8 0 D

open PerformanceTerm
variable (xs : List BookRanks.Row) (calendars : Calendar → Prop) (variants : TimingOfSale.EarlyPolicy → Bool → Prop)

variable (routes : BankPayment.Wire Nat String → WireConsistency.Reading → Prop)
variable (casesFX : BookFX.Scenario → Prop)
variable (f : Facts)
variable (levels : Levels → Prop)
variable (orders : Option PaymentComponents.Priority → Prop)
variable (choices : Pair → Prop)
variable (files : Records → Prop)
variable (tracks : Version → Prop)
variable (splits : BookMatrix.Case → Prop)
variable (reports : BookJointBasis.Record → Prop)
variable (logs : BookDemand.Entry → Prop)
variable {Idx Reason : Type} (batch : BookDefence.Cases Idx Reason)
variable (losses : BookLossShare.PairReport → Prop)
variable (observed : BookPriorityClaim.Report → Prop)
variable (deposits : BookLodgeTrace.File → Prop)
variable (conditions : BookTrigger.RecordSet → Prop)
variable (trades : BookSynallagma.Comparison → Prop)
variable (refusals : BookSynallagma.Withdrawal → Prop)
variable (plans : BookAccessory.Plan → Prop)
variable (fines : BookForfeit.File → Prop)
variable (claims : BookForfeit.Claim → Prop)
variable (rulings : BookForfeit.Ruling → Prop)
variable (guarantors : BookGuarantor.Scenario → Prop)
variable (successions : BookSubrogation.Case → Prop)
variable (refunds : List BookWarning.Transfer → Prop)
variable (dockets : BookDischarge.Docket → Prop)
variable (promises : BookPromise.Comparison → Prop)
def promiseBook :=
  BookClock.uniformDates mode part objected intact yes seq delta xs calendars ∧
  ∃ (ans : Block.values K) (z : FinalAnswers String),
    Block.solved ⟨none,.prohibited⟩ sarbash K C ans ∧
    finalSolved F ⟨none,.prohibited⟩ sarbash z ∧ finalLaw F sarbash z ∧
    finalBalance F counter (fun i => ans (.inl (.inl (.inr i)))) (fun i => ans (.inr i)) z ∧
    checkedWork mode (fun i => ans (.inl (.inl (.inr i)))) ∧
    wireReport (fun i => ans (.inr i)) ∧ noticeReport (fun i => ans (.inl (.inr i))) ∧
    cashReport (fun i => ans (.inr i)) ∧
    payerReport (fun i => ans (.inr i)) ∧
    (∀ p safe, variants p safe → ∀ cal, cal = {} ∨ calendars cal →
      Witness EarlyPerformanceConsistency.early (testAt cal p safe) (ans (.inr .early))) ∧
    (∀ w r, routes w r → Witness WireConsistency.bank (exampleAt w r) (ans (.inr .wire))) ∧
    (∀ s, casesFX s → BookFX.compatible (fun i => ans (.inr i)) s) ∧
    Witness UseInterestConsistency.period (assess f) (ans (.inr .use)) ∧
    (∀ l, levels l → Witness MaintenanceConsistency.maintenance (BookLiving.changed l) (z .support)) ∧
    accountLaw (fun i => ans (.inr i)) ∧
    (∀ o, orders o → BookQueue.replay (fun i => ans (.inr i)) o) ∧
    (∀ p, choices p → BookImpute.shared (fun i => ans (.inr i)) p) ∧
    (∀ rs, files rs → BookSlot.agrees (fun i => ans (.inl (.inl (.inr i)))) rs) ∧
    compared (fun i => ans (.inl (.inl (.inr i)))) ∧
    (∀ v, tracks v → demandAt (fun i => ans (.inl (.inl (.inr i)))) v) ∧
    (∀ s, splits s → paired (fun i => ans (.inl (.inl (.inl (.inr i))))) s) ∧
    (∀ s, reports s → BookJointBasis.explains (fun i => ans (.inl (.inl (.inl (.inr i))))) s) ∧
    (∀ s, logs s → extendsJoint (fun i => ans (.inl (.inl (.inl (.inr i))))) s) ∧
    defended batch (fun i => ans (.inl (.inl (.inl (.inr i))))) ∧
    (∀ s, losses s → pairOutcome (fun i => ans (.inl (.inl (.inl (.inr i))))) s) ∧
    (∀ s, observed s → compatibleHistory (fun i => ans (.inl (.inl (.inl (.inr i))))) s) ∧
    (∀ s, deposits s → sameResult (fun i => ans (.inl (.inl (.inl (.inr i))))) s) ∧
    (∀ s, conditions s → BookTrigger.compare (fun i => ans (.inl (.inr i))) s) ∧
    (∀ s, trades s → sameClaims (fun i => ans (.inl (.inr i))) s) ∧
    (∀ s, refusals s → BookSynallagma.stable (fun i => ans (.inl (.inr i))) s) ∧
    (∀ s, plans s → BookAccessory.linked (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, fines s → BookForfeit.realizable (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, claims s → BookForfeit.justified (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, rulings s → BookForfeit.feasible (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, guarantors s → BookGuarantor.supports (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, successions s → BookSubrogation.heard (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, refunds s → BookWarning.explains (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, dockets s → BookDischarge.supports (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) s) ∧
    (∀ s, promises s → BookPromise.agreesWith (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inl i))))))) s) ∧
    ∃ r q, recorded (BookRanks.ledger mode) (ans (.inl (.inl (.inr .priority)))) r ∧
      matchesRows 8 (r::xs) q ∧
      q.claims.total + BookRanks.total BookRanks.Row.paid (r::xs) = 8 + BookRanks.total BookRanks.Row.opening (r::xs)



theorem promiseBook105 :
    promiseBook mode part objected intact yes seq delta xs calendars variants routes casesFX f levels orders choices files tracks splits reports logs batch losses observed deposits conditions trades refusals plans fines claims rulings guarantors successions refunds dockets promises ↔
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      (
      ((((0 ≤ delta ∧ delta ≤ 30) ∧ BookRanks.total BookRanks.Row.promised xs ≤ 3) ∧
         (∀ cal, calendars cal → 1 ∉ cal.closedDays ∧ 4 ∉ cal.closedDays)) ∧
         (∀ p safe, variants p safe → p.permits = false ∧ safe = true)) ∧
      (∀ w r, routes w r → w.creditorOffice = "Москва" ∧
        WireConsistency.legalDay w r = some (some 1)) ) ∧
      (∀ s, casesFX s → matchesCounter s)) ∧ BookYield.fits f) ∧ (∀ l, levels l → preserves l)) ∧
      (∀ o, orders o → (BookQueue.priority o).third = .principal)) ∧ (∀ p, choices p → sameOrder p)) ∧ (∀ rs, files rs → confirms rs)) ∧ (∀ v, tracks v → preservesClaim v)) ∧ (∀ s, splits s → BookMatrix.admitted s)) ∧ (∀ s, reports s → BookJointBasis.compatible s)) ∧ (∀ s, logs s → auditEntry s)) ∧ BookDefence.ready batch) ∧ (∀ s, losses s → matchesPair s)) ∧ (∀ s, observed s → matchesReport s)) ∧ (∀ s, deposits s → collection s)) ∧ (∀ s, conditions s → agreesAtFive s)) ∧ (∀ s, trades s → ten s)) ∧ (∀ s, refusals s → BookSynallagma.coherent s)) ∧ (∀ s, plans s → allowedPlan s)) ∧ (∀ s, fines s → checkFile s = true)) ∧ (∀ s, claims s → matchesClaim s)) ∧ (∀ s, rulings s → exactRange s)) ∧ (∀ s, guarantors s → BookGuarantor.accepted s)) ∧ (∀ s, successions s → BookSubrogation.consistent s)) ∧ (∀ s, refunds s → BookWarning.possible s = true)) ∧ (∀ s, dockets s → validDocket s)) ∧ (∀ s, promises s → BookPromise.solutions s.source (BookPromise.readings s) ≠ []) := by
  rw [← dischargeBook105]
  constructor
  · rintro ⟨v,ans,z,sol,fin,law,bal,work,wire,notice,cash,payer,check,bank,fx,interest,support,ac,ordersOk,matchP,hist,comp,alt,dist,reg,lg,df,lsOk,obsOk,depOk,condOk,tradeOk,refOk,plOk,fnOk,clOk,ruOk,guOk,suOk,rfOk,dkOk,mat,extra⟩
    refine ⟨⟨v,ans,z,sol,fin,law,bal,work,wire,notice,cash,payer,check,bank,fx,interest,support,ac,ordersOk,matchP,hist,comp,alt,dist,reg,lg,df,lsOk,obsOk,depOk,condOk,tradeOk,refOk,plOk,fnOk,clOk,ruOk,guOk,suOk,rfOk,dkOk,extra⟩,?_⟩
    exact fun s hs => (comparison_iff _ (fun i => sol (.inl (.inl (.inl (.inl (.inl (.inl i))))))) s).mp (mat s hs)
  rintro ⟨⟨v,ans,z,sol,fin,law,bal,work,wire,notice,cash,payer,check,bank,fx,interest,support,ac,ordersOk,matchP,hist,comp,alt,dist,reg,lg,df,lsOk,obsOk,depOk,condOk,tradeOk,refOk,plOk,fnOk,clOk,ruOk,guOk,suOk,rfOk,dkOk,extra⟩,mat⟩
  refine ⟨v,ans,z,sol,fin,law,bal,work,wire,notice,cash,payer,check,bank,fx,interest,support,ac,ordersOk,matchP,hist,comp,alt,dist,reg,lg,df,lsOk,obsOk,depOk,condOk,tradeOk,refOk,plOk,fnOk,clOk,ruOk,guOk,suOk,rfOk,dkOk,?_,extra⟩
  exact fun s hs => (comparison_iff _ (fun i => sol (.inl (.inl (.inl (.inl (.inl (.inl i))))))) s).mpr (mat s hs)

end Obligations.Audit.BookPromise
