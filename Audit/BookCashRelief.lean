import Audit.BookCashScope
import Audit.BookReliefJoint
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
variable (journal : BookRelief.Journal file) (credit : BookRelief.Credit file)
open BookRelief

def reviewedScenarios (observed : State) :=
  coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ∧
  ∃ branch, subject file branch = (BookElection.hearing file hearing).obligation.duty.content ∧
    localResult file journal credit hearing record branch day observed ∧
    observed.penalty = penalty

theorem reviewed_exact (observed : State) :
    reviewedScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount journal credit observed ↔
    coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ∧
    candidate file journal .work ∧
    observed = ⟨0,pending file hearing day,penalty⟩ := by
  have details (prior : coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount) :
      hearing.day ≤ day ∧ penalty = BookElection.accrued file hearing record day := by
    have election := prior.1.1.1.1.1.1
    have after := election.2.1.2.2.2
    exact ⟨after,(BookElection.branches_exact file hearing record day offer after penalty).mp
      election.2.2.2⟩
  constructor
  · rintro ⟨prior,branch,same,read,eq⟩
    obtain ⟨after,paid⟩ := details prior
    cases branch
    · exact False.elim ((BookElection.pair file).distinct same)
    · obtain ⟨ok,rfl⟩ := (local_exact _ _ _ _ _ _ _ after _).mp read
      exact ⟨prior,ok,by rw [paid]; rfl⟩
  · rintro ⟨prior,ok,rfl⟩
    obtain ⟨after,paid⟩ := details prior
    exact ⟨prior,.work,rfl,(local_exact _ _ _ _ _ _ _ after _).mpr ⟨ok,by rw [paid]; rfl⟩,rfl⟩

end Obligations.Audit.BookCash
