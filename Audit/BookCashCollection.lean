import Audit.BookCashRemedies
import Audit.BookWorkRecovery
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


variable (refusal : Bool) (cost spot : Nat) (method : BookWork.Remedy)
variable (flow : BookWork.Flow file (BookWork.lossBy file quote spot method))
variable (called due extra : Nat)

def collectionLaw :=
  remediesLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost ∧
  BookWork.comparisons file s.second.id hearing incident quote spot ∧
  BookWork.recoveryLaw file hearing flow called due extra ∧
  (BookWork.debtRef file flow).creditor = actor.claim.creditor ∧
  (BookWork.debtRef file flow).principal = actor.claim.debtor ∧
  (BookWork.debtRef file flow).debt = actor.claim.duty ∧
  (method = .expense → due + flow.paid = cost) ∧
  (method = .deal → due + flow.paid = quote.fee - file.amount) ∧
  (method = .current → due + flow.paid = spot - file.amount)

theorem collection_exact :
    collectionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra ↔
    remediesLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost ∧ BookWork.supported file hearing flow called ∧
    due = BookWork.lossBy file quote spot method - flow.paid ∧ extra = min due called := by
  constructor
  · rintro ⟨prior,_,w,_⟩
    exact ⟨prior,(BookWork.recovery_exact _ _ _ _ _ _).mp w⟩
  · rintro ⟨prior,valid,rfl,rfl⟩
    obtain ⟨work,same,facts,_,price⟩ := (remedies_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost).mp prior
    obtain ⟨_,_,who,status⟩ := (work_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident _ _ _).mp work
    have link := same
    rw [who] at link
    have cover := BookWork.cover_read file s.second.id hearing incident quote spot facts.1 link status.symm
    have w := (BookWork.recovery_exact file hearing flow called _ _).mpr ⟨valid,rfl,rfl⟩
    have total := Nat.sub_add_cancel flow.within
    refine ⟨prior,cover,w,?_,?_,?_,?_,?_,?_⟩
    · rw [same]; rfl
    · rw [same]; rfl
    · rw [same]; rfl
    · intro sel
      rw [total,price]
      exact congrArg (BookWork.lossBy file quote spot) sel
    · intro sel
      rw [total]
      exact congrArg (BookWork.lossBy file quote spot) sel
    · intro sel
      rw [total]
      exact congrArg (BookWork.lossBy file quote spot) sel

theorem collection_registered (P : Type) [DecidableEq P] :
    Paragraphs.Specializes IntercreditorConsistency.allocation (Paragraphs.entry ⟨.performance,1⟩).statement ∧
    Paragraphs.Specializes (CoverPriceConsistency.model String P)
      (Paragraphs.entry ⟨.liability,1⟩).statement ∧
    Paragraphs.Specializes (SubsidiaryBalanceConsistency.model String P Nat)
      (Paragraphs.entry ⟨.liability,7⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
