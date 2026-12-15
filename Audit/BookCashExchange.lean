import Audit.BookCashClaimants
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

def paidAt (day : Nat) :=
  plan.paid + outcome.used + credited group + entry.credited day

def fullAtCut := decide (entry.credited g.horizon.cut.day = remaining group)

def exchangeLaw (balance : Nat) :=
  lodgedLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry balance ∧
  order.reading = (if profile.legalIncome then .legalRule else .sarbashProposal) ∧
  (fullAtCut g days plan outcome group entry = true ↔
    paidAt g days plan outcome group entry g.horizon.cut.day = (priceLedger g days plan).price) ∧
  (balance = 0 → fullAtCut g days plan outcome group entry = true) ∧
  (∃ pos, BookExchange.law (priceLedger g days plan) pos
    (paidAt g days plan outcome group entry order.asOf) order.asOf balance) ∧
  BookOmission.law (priceLedger g days plan) clause
    (fullAtCut g days plan outcome group entry) order.asOf profile

theorem exchange_exact (balance : Nat) :
    exchangeLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile balance ↔
    lodgedLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry balance ∧
    order.reading = (if profile.legalIncome then .legalRule else .sarbashProposal) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  rintro ⟨prior,reading⟩
  obtain ⟨ok,_,total,_⟩ := prior.2.1.2.2
  have mature := Nat.le_trans entry.ordered ok.2.2.2
  have price : plan.paid + outcome.used + credited group + remaining group =
      (priceLedger g days plan).price := prior.1.2.2
  have final : paidAt g days plan outcome group entry order.asOf + balance =
      (priceLedger g days plan).price := prior.2.2
  have pos := pool.unpaid
  have within : entry.principal ≤ remaining group := BookLodging.limits _ _ _ ok
  have first : entry.credited order.asOf ≤ entry.credited g.horizon.cut.day := by
    have low : g.horizon.cut.day ≤ order.asOf := mature
    unfold Deposit.Entry.credited SubstitutePerformance.DepositOutcome.creditVisible
    cases entry.outcome <;> simp [low] <;> split <;> split <;> omega
  have cap : entry.credited g.horizon.cut.day ≤ remaining group := by
    unfold Deposit.Entry.credited
    split <;> omega
  refine ⟨prior,reading,?_,?_,⟨by omega,BookExchange.read _ _ _ _ _ mature final⟩,
    BookOmission.read _ _ _ _ _ mature⟩
  · simp only [fullAtCut,decide_eq_true_eq,paidAt]
    omega
  · simp only [fullAtCut,decide_eq_true_eq]
    omega

theorem exchange_run (balance : Nat) :
    (∃ last, exchangeLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last clause profile balance) ↔
    depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ∧ BookLodging.post pool order = some balance ∧
    order.reading = (if profile.legalIncome then .legalRule else .sarbashProposal) := by
  constructor
  · rintro ⟨last,proof⟩
    obtain ⟨prior,posted⟩ := (lodged_run g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order balance).mp ⟨last,proof.1⟩
    exact ⟨prior,posted,proof.2.1⟩
  · rintro ⟨prior,posted,reading⟩
    obtain ⟨last,yes⟩ := (lodged_run g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order balance).mpr ⟨prior,posted⟩
    exact ⟨last,(exchange_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last clause profile balance).mpr ⟨yes,reading⟩⟩

theorem exchange_registered (P : Type) :
    Paragraphs.Specializes (UnilateralConsistency.exerciseModel (P := P) (A := Unit))
      (Paragraphs.entry ⟨.performance,3⟩).statement ∧
    Paragraphs.Specializes ConditionalConsistency.model
      (Paragraphs.entry ⟨.performance,24⟩).statement ∧
    Paragraphs.Specializes (ReciprocalConsistency.model (P := P) (A := SaleAct Unit))
      (Paragraphs.entry ⟨.performance,25⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
