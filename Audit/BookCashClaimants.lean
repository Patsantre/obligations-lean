import Audit.BookCashCoDebtors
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

def lodgedLaw (balance : Nat) :=
  groupLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group (remaining group) ∧ BookLodging.deposited pool order entry balance ∧
  plan.paid + outcome.used + credited group + entry.credited order.asOf + balance =
    ((days g.horizon.cut.day).debts .second).principal

theorem lodged_exact (balance : Nat) :
    lodgedLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry balance ↔
    depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ∧ BookLodging.ready pool order entry ∧
    balance = BookLodging.due (l := priceLedger g days plan) order entry (remaining group) := by
  constructor
  · rintro ⟨prior,proof,_⟩
    exact ⟨prior.1,(BookLodging.deposit_exact _ _ _ _).mp proof⟩
  · rintro ⟨prior,ok,rfl⟩
    have old := (group_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group _).mpr ⟨prior,rfl⟩
    have posted := (BookLodging.deposit_exact pool order entry _).mpr ⟨ok,rfl⟩
    refine ⟨old,posted,?_⟩
    obtain ⟨_,_,sum,_⟩ := posted.2.2
    have h := old.2.2
    omega

theorem lodged_run (balance : Nat) :
    (∃ last, lodgedLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last balance) ↔
    depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ∧ BookLodging.post pool order = some balance := by
  rw [BookLodging.post_exact]
  constructor
  · rintro ⟨last,h⟩
    exact ⟨h.1.1,last,h.2.1⟩
  · rintro ⟨old,last,w⟩
    exact ⟨last,(lodged_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order last balance).mpr
      ⟨old,(BookLodging.deposit_exact _ _ _ _).mp w⟩⟩

theorem lodged_registered (num face : Nat) (P : Type) [DecidableEq P]
    (venue : Deposit.Venue) (day : Nat) :
    Paragraphs.Specializes (SolidaryCreditorConsistency.model (P := P) (n := num) (face := face))
      (Paragraphs.entry ⟨.performance,22⟩).statement ∧
    Paragraphs.Specializes (DepositConsistency.model (P := P) (I := Unit) (venue := venue) (lodged := day))
      (Paragraphs.entry ⟨.performance,23⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
