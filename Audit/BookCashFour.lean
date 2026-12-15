import Audit.BookCashVariants
namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

variable (k : Bond P)

variable (j : Attempt String P) (early : Refusal)
variable (status : Support) (n : Nat)
variable (last : StatutoryDebt.Balance P Nat)

variable (f : Closing) (first second : Proposal P) (before after : Nat)

open IndependentGuarantee.GuarantorLiability (Award Interest)
variable (bank : BookBank.Contract P) (rates : Interest) (t : ClosingResult P) (v : Award String P)

open BookCoDebtors
variable (plan : BookDeposit.Plan) (outcome : BookDeposit.Totals)
variable {count : Nat} (group : Extension (priceLedger g days plan) outcome count)


variable {num : Nat} {venue : Deposit.Venue}
variable (pool : BookLodging.Pool group num) (order : BookLodging.Instruction venue)
variable (entry : BookLodging.Cash venue g.horizon.cut.day)


variable (clause : BookOmission.Clause) (profile : BookReadings.Profile)


variable (file : BookElection.File P)
variable (hearing : BookElection.Hearing file)
variable (record : PerformanceInKind.CourtRecord (BookElection.hearing file hearing))
variable (day : Nat) (offer : BookElection.Offer file)


variable (issuer : PublicAct.Issuer P) (route : ClaimTransfer.Statutory.Evidence)
variable (incident : BookWork.Incident file)


variable (penalty : Nat) (actor : PerformanceActors.Attribution String P)
variable (blocked : Bool) (quote : BookWork.Quote file)


variable (refusal : Bool) (cost spot : Nat) (method : BookWork.Remedy)
variable (flow : BookWork.Flow file (BookWork.lossBy file quote spot method))
variable (called due extra : Nat)


variable (rest : Nat) (positive : 0 < rest) (smaller : rest < due)

variable (part objected intact : Bool) (vote : ClaimTransfer.Statutory.Evidence)
variable (settled forgiven : Nat) (kept : Bool)
open PersonalLiquidationConsistency (Sequence)


variable (seq : Sequence) (certain : Bool) (amount : Nat)

open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (loss : Nat) (proved : Option IndependentGuarantee.BeneficiaryLiability.Shares)
  (bound : loss ≤ bank.paid)
  (okShares : ∀ sh, proved = some sh →
    GuaranteeLossConsistency.feasible (BookBank.pockets (bankLedger p c h bank t)) loss sh)

def jointFour (delta : Int) (sheet : BookBankGap.Field → Int) :=
  coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ∧
  g.profile = profile ∧
  sameAward g p a z days r ev qs ds c x e u choice m mode h k j early f t ∧
  BookFine.possible (docket g days) choice ∧
  let l := bankLedger p c h bank t
  BookBankGap.possible (BookBankGap.fromLedger l v loss proved bound okShares)
    (some delta) profile sheet ∧
  sheet .gross = v.grossLiability ∧ sheet .balance = v.grossLiability ∧
  sheet .bank + sheet .principal = loss ∧ sheet .surety = 0 ∧
  sheet .bank - sheet .balance = delta

theorem joint_four_exact (ok : inputs g p a z days) (delta : Int) (sheet : BookBankGap.Field → Int) :
    jointFour g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount loss proved bound okShares delta sheet ↔
      coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ∧ g.profile = profile ∧ BookSanctions.allowed (docket g days) choice ∧
      BookBankGap.possible (BookBankGap.fromLedger (bankLedger p c h bank t) v loss proved bound okShares)
        (some delta) profile sheet := by
  have cond : conditions g days := ok.2.2.2.2.2.2.2.2
  have fine := BookFine.range_exact (docket g days) cond.2.2.2.1 choice
  constructor
  · rintro ⟨prior,same,_,choiceOK,report,_⟩
    exact ⟨prior,same,fine.mp choiceOK,report⟩
  · rintro ⟨prior,same,allowed,report⟩
    have bankOK := prior.1.1.1.1.1.1.1.1.1.1.1.2.1
    have own := bankOK.1.2.2.2.2.2.2.2
    have fineOK := fine.mpr allowed
    have runs := (stages g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ok prior).mpr fineOK
    obtain ⟨sh,_,total,zero,diff,rfl⟩ :=
      (BookBankGap.ledger_range _ _ _ _ own delta profile bound okShares sheet).mp report
    refine ⟨prior,same,runs,fineOK,report,rfl,rfl,?_,?_,diff⟩
    · simp [BookBankGap.sheet,← total]
    · simp [BookBankGap.sheet,zero]

theorem joint_four_test (ok : inputs g p a z days) (delta : Int) :
    (∃ sheet, jointFour g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount loss proved bound okShares delta sheet) ↔
      coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ∧ g.profile = profile ∧ BookSanctions.allowed (docket g days) choice ∧
      BookBankGap.passes (BookBankGap.fromLedger (bankLedger p c h bank t) v loss proved bound okShares)
        delta = true := by
  let ctx := BookBankGap.fromLedger (bankLedger p c h bank t) v loss proved bound okShares
  rw [BookBankGap.test_exact ctx delta profile,BookBankGap.works_exact]
  constructor
  · rintro ⟨sheet,w⟩
    obtain ⟨prior,same,allow,report⟩ := (joint_four_exact g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount loss proved bound okShares ok delta sheet).mp w
    obtain ⟨sh,vv,fit,_⟩ := (BookBankGap.range_exact ..).mp report
    exact ⟨prior,same,allow,sh,vv,fit⟩
  · rintro ⟨prior,same,allow,sh,vv,fit⟩
    exact ⟨_,(joint_four_exact g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount loss proved bound okShares ok delta _).mpr
      ⟨prior,same,allow,(BookBankGap.range_exact ..).mpr ⟨sh,vv,fit,rfl⟩⟩⟩

theorem joint_four_unique (delta : Int) (o q : BookBankGap.Field → Int)
    (x₁ : jointFour g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount loss proved bound okShares delta o)
    (x₂ : jointFour g p a z days r ev qs ds c x e u choice m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount loss proved bound okShares delta q) : o = q := by
  have bankOK := x₁.1.1.1.1.1.1.1.1.1.1.1.1.2.1
  exact BookBankGap.ledger_unique _ _ _ _ bankOK.1.2.2.2.2.2.2.2 delta profile bound okShares
    o q x₁.2.2.2.2.1 x₂.2.2.2.2.1

end Obligations.Audit.BookCash
