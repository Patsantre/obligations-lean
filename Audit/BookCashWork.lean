import Audit.BookCashElection
import Audit.BookWorkActor
import Audit.BookElectionCourt
import Audit.BookOmission
import Audit.BookClaimants
import Audit.BookCoDebtors
import Audit.BookBankRegistered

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

def openWork :=
  (BookElection.hearing file hearing).obligation.DueAndOutstanding file.requested ∧
  BookWork.ready file s.second.id issuer route

def workLaw (penalty : Nat) (actor : PerformanceActors.Attribution String P) (status : Penalty.Liability) :=
  electionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer penalty ∧
  (BookElection.hearing file hearing).obligation.DueAndOutstanding file.requested ∧
  BookWork.routeLaw file s.second.id issuer route ∧
  BookWork.actorLaw file s.second.id incident actor status ∧
  route.atTime (BookWork.moment file 2) = some true ∧
  actor.claim.contract = s.second.id ∧ actor.claim.creditor = s.seller ∧
  actor.claim.duty = (BookWork.duty file s.second.id).target.duty ∧
  (BookElection.hearing file hearing).obligation.duty.content =
    .perform (.work actor.claim.duty)

theorem work_exact (penalty : Nat) (actor : PerformanceActors.Attribution String P)
    (status : Penalty.Liability) :
    workLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor status ↔
    electionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer penalty ∧ openWork (s := s) file hearing issuer route ∧
    actor = BookWork.result file s.second.id incident ∧ status = BookWork.liability file s.second.id incident := by
  constructor
  · rintro ⟨prior,due,possible,w,_⟩
    exact ⟨prior,⟨due,possible.1⟩,(BookWork.actor_exact _ _ _ _ _).mp w⟩
  · rintro ⟨prior,⟨due,ok⟩,rfl,rfl⟩
    have w := (BookWork.actor_exact file s.second.id incident _ _).mpr ⟨rfl,rfl⟩
    obtain ⟨same,contract,creditor,_⟩ := w.2.2.2
    exact ⟨prior,due,(BookWork.route_exact _ _ _ _).mpr ok,w,
      BookWork.required _ _ _ _ ok,contract,creditor.trans prior.2.1.2.1,same,by rw [same]; rfl⟩

theorem work_unique {penalty penalty' : Nat} {actor actor' : PerformanceActors.Attribution String P}
    {status status' : Penalty.Liability}
    (one : workLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor status)
    (two : workLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty' actor' status') :
    penalty = penalty' ∧ actor = actor' ∧ status = status' := by
  obtain ⟨prior,_,a1,s1⟩ := (work_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident _ _ _).mp one
  obtain ⟨prior',_,a2,s2⟩ := (work_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident _ _ _).mp two
  have p1 := (election_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer _).mp prior
  have p2 := (election_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer _).mp prior'
  exact ⟨p1.2.2.trans p2.2.2.symm,a1.trans a2.symm,s1.trans s2.symm⟩

theorem work_registered (P : Type) [DecidableEq P] :
    Paragraphs.Specializes (ResponsibilityConsistency.model String P)
      (Paragraphs.entry ⟨.liability,9⟩).statement ∧
    Paragraphs.Specializes (PerformerConsistency.model String P)
      (Paragraphs.entry ⟨.liability,10⟩).statement ∧
    Paragraphs.Specializes (PerformerConsistency.model String P)
      (Paragraphs.entry ⟨.liability,11⟩).statement ∧
    Paragraphs.Specializes (AlternativePerformanceConsistency.model P)
      (Paragraphs.entry ⟨.termination,9⟩).statement ∧
    Paragraphs.Specializes (AlternativePerformanceConsistency.model P)
      (Paragraphs.entry ⟨.termination,10⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
