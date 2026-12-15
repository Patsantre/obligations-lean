import Audit.BookCashBankRun
import Audit.BookDepositJournal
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

variable (plan : BookDeposit.Plan) (outcome : BookDeposit.Totals)

def priceLedger : BookDeposit.Ledger P :=
  ⟨s.buyer,s.seller,s.second.id,(duty g days).source.claim.quantity,g.horizon.cut,plan⟩

def previousRows := reserved g p x ++ r.payments.map ClaimTransfer.Entry.id ++
  (finalPlan p c u k f).journal.map ClaimTransfer.Entry.id ++
  (h.payments ++ h.other).map Paid.id ++ [m.notice.id,bank.id,bank.request]

def postDeposit : Option BookDeposit.Totals :=
  if s.second.dueDay ≤ g.horizon.cut.day then
    BookDeposit.verify (priceLedger g days plan) (previousRows g p r c x u m h k f bank)
  else none

def depositLaw :=
  bankLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v ∧ s.second.dueDay ≤ g.horizon.cut.day ∧
  BookDeposit.settled (priceLedger g days plan) (previousRows g p r c x u m h k f bank) outcome ∧
  ∃ o, refusalLaw g days early o ∧ o.stillDue = true ∧
    plan.paid + outcome.used + outcome.due = ((days g.horizon.cut.day).debts .second).principal

theorem deposit_exact (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ↔
    runBank g p a z days r ev qs ds c x e u m mode h k f bank rates = some (t,v) ∧ bankChecks p c h j bank t v ∧
    postDeposit g p days r c x u m h k f bank plan = some outcome := by
  unfold depositLaw postDeposit
  rw [bank_certified g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v ok iso ready]
  constructor
  · rintro ⟨⟨run,checks⟩,due,settled,_⟩
    exact ⟨run,checks,by rw [if_pos due,BookDeposit.verify_exact]; exact settled⟩
  · rintro ⟨run,checks,test⟩
    split at test
    · rename_i due
      have settled := (BookDeposit.verify_exact _ _ _).mp test
      obtain ⟨_,o,w,alive,_⟩ := second_read g p a z days j early ok iso ready
      exact ⟨⟨run,checks⟩,due,settled,o,w,alive.mpr ⟨due,iso.2.2.2.2.2⟩,settled.2.2.2.2.2.2.2.1⟩
    · contradiction

theorem deposit_unique (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j)
    {t' v' outcome'} (one : depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome)
    (two : depositLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t' v' plan outcome') :
    t = t' ∧ v = v' ∧ outcome = outcome' := by
  obtain ⟨run,_,test⟩ := (deposit_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome ok iso ready).mp one
  obtain ⟨run',_,test'⟩ := (deposit_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t' v' plan outcome' ok iso ready).mp two
  exact ⟨(Prod.mk.inj (Option.some.inj (run.symm.trans run'))).1,
    (Prod.mk.inj (Option.some.inj (run.symm.trans run'))).2,Option.some.inj (test.symm.trans test')⟩

theorem deposit_registered (P : Type) [DecidableEq P] :
    Paragraphs.Specializes (EarnestConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,24⟩).statement ∧
    Paragraphs.Specializes (EarnestConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,25⟩).statement ∧
    Paragraphs.Specializes (SecurityFundConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,26⟩).statement ∧
    Paragraphs.Specializes (SecurityFundConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,27⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
