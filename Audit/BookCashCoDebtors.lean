import Audit.BookCashDeposit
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

def groupLaw (due : Nat) :=
  depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ∧ BookCoDebtors.law group due ∧
  plan.paid + outcome.used + credited group + due =
    ((days g.horizon.cut.day).debts .second).principal

theorem group_exact (due : Nat) :
    groupLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group due ↔
    depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ∧ due = remaining group := by
  constructor
  · rintro ⟨prior,w,_⟩
    exact ⟨prior,((exact_result group due).mp w).1⟩
  · rintro ⟨prior,rfl⟩
    obtain ⟨_,_,eq⟩ := prior.2.2.2
    have result := realize group
    have pos := ((exact_result group _).mp result).2
    exact ⟨prior,result,by omega⟩

theorem group_registered (n : Nat) (P : Type) (face : Nat) :
    Paragraphs.Specializes (PluralConsistency.several (n := n))
      (Paragraphs.entry ⟨.performance,17⟩).statement ∧
    Paragraphs.Specializes (PluralConsistency.solidary (n := n))
      (Paragraphs.entry ⟨.performance,18⟩).statement ∧
    Paragraphs.Specializes (PluralConsistency.solidary (n := n))
      (Paragraphs.entry ⟨.performance,19⟩).statement ∧
    Paragraphs.Specializes (PluralConsistency.solidary (n := n))
      (Paragraphs.entry ⟨.performance,20⟩).statement ∧
    Paragraphs.Specializes (RecourseConsistency.model (P := P) (face := face) (n := n))
      (Paragraphs.entry ⟨.performance,21⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash

namespace Obligations.Audit.BookCoDebtors
open PluralObligation Recourse
variable {P : Type} {l : BookDeposit.Ledger P} {o : BookDeposit.Totals}
variable (x : Extension l o 2)

/-- Отдельная трактовка для пары по п. 53 Пленума № 54.
Не включается в основную ветвь. -/
def plenum54 (other : Fin 2) (repaid : Nat) :=
  betweenTwo (PluralConsistency.ledger (solidAt x 2).history (atStep l 2))
    x.shares x.parties id x.payer other repaid

theorem plenum54_read (solid : x.grounds.regime = .solidary)
    (other : Fin 2) (distinct : other ≠ x.payer) (repaid : Nat) :
    plenum54 x other repaid =
      Money.paymentDuty (x.parties.member other) (x.parties.member x.payer) id
        (credited x - x.shares.amount x.payer - repaid) := by
  have step (i j : Nat) : (atStep l i).before (atStep l j) = decide (i < j) := by
    simp [Surety.Moment.before,atStep,BookDeposit.stamp,Nat.add_lt_add_iff_left]
  simp [plenum54,betweenTwo,distinct,initialExcess,PluralConsistency.ledger,
    PluralConsistency.eventsAt,solidAt,List.filter,step,Account.afterEvent,Account.post,
    Account.attributed,Account.creditable,Account.claimAmount,Account.remaining,
    Account.received,Account.start,credited,solid]
  rw [show min (min x.tender o.due) o.due = min x.tender o.due by omega]

end Obligations.Audit.BookCoDebtors
