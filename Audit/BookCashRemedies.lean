import Audit.BookCashWork
import Audit.BookWorkRemedies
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


variable (penalty : Nat) (actor : PerformanceActors.Attribution String P)
variable (blocked : Bool) (quote : BookWork.Quote file)

/-- На слушании сопоставляем продолжение первоначального исполнения и
отдельный сценарий с заказом замены на весь ещё открытый объём. -/
def remediesLaw (refusal : Bool) (cost : Nat) :=
  workLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor .liable ∧ actor.claim = BookWork.ref file s.second.id ∧
  BookWork.delayLaw file s.second.id hearing blocked refusal ∧
  BookWork.keeps file s.second.id hearing incident ∧
  BookWork.replacement file s.second.id hearing incident quote cost ∧
  (BookWork.order file s.second.id hearing incident quote).breach.ref = actor.claim ∧
  (BookWork.matter file s.second.id hearing incident).breach.ref = actor.claim

theorem remedies_exact (refusal : Bool) (cost : Nat) :
    remediesLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost ↔
    workLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor .liable ∧ actor.claim = BookWork.ref file s.second.id ∧
    BookWork.delayFacts file s.second.id hearing blocked ∧
    refusal = !blocked ∧ cost = BookWork.expense file quote := by
  constructor
  · rintro ⟨prior,same,d,_,report,_⟩
    obtain ⟨facts,value⟩ := (BookWork.delay_exact _ _ _ _ _).mp d
    obtain ⟨_,_,who,status⟩ := (work_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident _ _ _).mp prior
    rw [who] at same
    exact ⟨prior,who.symm ▸ same,facts,value,
      (BookWork.cost_exact _ _ _ _ _ facts.1 same status.symm _).mp report⟩
  · rintro ⟨prior,same,facts,rfl,rfl⟩
    obtain ⟨_,_,who,status⟩ := (work_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident _ _ _).mp prior
    subst actor
    exact ⟨prior,same,(BookWork.delay_exact _ _ _ _ _).mpr ⟨facts,rfl⟩,
      BookWork.retained _ _ _ _ facts.1 same,
      (BookWork.cost_exact _ _ _ _ _ facts.1 same status.symm _).mpr rfl,rfl,rfl⟩

theorem remedies_registered (P : Type) [DecidableEq P] :
    Paragraphs.Specializes (CompensatedPerformanceConsistency.model String P BookElection.Act)
      (Paragraphs.entry ⟨.liability,4⟩).statement ∧
    Paragraphs.Specializes (ReplacementWorkConsistency.model String P)
      (Paragraphs.entry ⟨.liability,5⟩).statement ∧
    Paragraphs.Specializes MutualDelayConsistency.model (Paragraphs.entry ⟨.liability,13⟩).statement ∧
    Paragraphs.Specializes MutualDelayConsistency.model (Paragraphs.entry ⟨.liability,14⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
