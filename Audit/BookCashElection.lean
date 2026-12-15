import Audit.BookCashExchange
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

def attached :=
  file.buyer = s.buyer ∧ file.seller = s.seller ∧ order.asOf ≤ file.formed ∧ hearing.day ≤ day

def electionLaw (penalty : Nat) :=
  exchangeLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file.amount ∧
  attached (s := s) order file hearing day ∧
  (∃ pos, BookExchange.claim (priceLedger g days plan) pos
    (paidAt g days plan outcome group entry order.asOf) order.asOf file.amount) ∧
  BookElection.branches file hearing record day offer penalty

theorem election_exact (penalty : Nat) :
    electionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer penalty ↔
    exchangeLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file.amount ∧
    attached (s := s) order file hearing day ∧ penalty = BookElection.accrued file hearing record day := by
  constructor
  · rintro ⟨prior,linked,_,w⟩
    exact ⟨prior,linked,(BookElection.branches_exact _ _ _ _ _ linked.2.2.2 _).mp w⟩
  · rintro ⟨prior,linked,eq⟩
    obtain ⟨pos,_,_,all⟩ := prior.2.2.2.2.1
    exact ⟨prior,linked,⟨pos,((all file.amount).1.trans (all file.amount).2).mpr
      ⟨file.positive,Nat.le_refl _⟩⟩,(BookElection.branches_exact _ _ _ _ _ linked.2.2.2 _).mpr eq⟩

theorem election_run (penalty : Nat) :
    (∃ last, electionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last clause profile file hearing record day offer penalty) ↔
    depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ∧ BookLodging.post pool order = some file.amount ∧
    order.reading = (if profile.legalIncome then .legalRule else .sarbashProposal) ∧
    attached (s := s) order file hearing day ∧ penalty = BookElection.accrued file hearing record day := by
  constructor
  · rintro ⟨last,w⟩
    obtain ⟨previous,tail⟩ := (election_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last clause profile file hearing record day offer penalty).mp w
    obtain ⟨prior,posted,reading⟩ := (exchange_run g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order clause profile file.amount).mp ⟨last,previous⟩
    exact ⟨prior,posted,reading,tail⟩
  · rintro ⟨prior,posted,reading,tail⟩
    obtain ⟨last,previous⟩ := (exchange_run g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order clause profile file.amount).mpr ⟨prior,posted,reading⟩
    exact ⟨last,(election_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last clause profile file hearing record day offer penalty).mpr ⟨previous,tail⟩⟩

theorem election_registered (P : Type) :
    Paragraphs.Specializes (ChoiceConsistency.alternative (Content BookElection.Act))
      (Paragraphs.entry ⟨.notion,3⟩).statement ∧
    Paragraphs.Specializes (ChoiceConsistency.facultative BookElection.Act)
      (Paragraphs.entry ⟨.notion,4⟩).statement ∧
    Paragraphs.Specializes (InKindConsistency.court P BookElection.Act)
      (Paragraphs.entry ⟨.notion,5⟩).statement ∧
    Paragraphs.Specializes (ChoiceConsistency.alternative (Content BookElection.Act))
      (Paragraphs.entry ⟨.performance,15⟩).statement ∧
    Paragraphs.Specializes (ChoiceConsistency.facultative BookElection.Act)
      (Paragraphs.entry ⟨.performance,16⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
