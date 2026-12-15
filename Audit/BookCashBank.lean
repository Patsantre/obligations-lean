import Audit.BookCashCloseExact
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

def bankLedger : BookBank.Ledger P :=
  ⟨h.heir,c.buyer,contractId p,h.cut.day,t.2.2.2.afterPayments,bank⟩

/-- Отдельная сверка при установлении зачёта выплаты в счёт той же потери.
Не превращает выплату по гарантии в платёж по основному долгу. -/
def overlap (l : BookBank.Ledger P) := min l.balance l.contract.paid

def separateBooks :=
  let l := bankLedger p c h bank t
  let stage := t.2.2.1.1
  let last := t.2.2.2
  let plan := finalPlan p c u k f
  let moved := dischargedByBond p plan stage k
  BookBank.credit l + BookBank.residual l = BookBank.charged l ∧
  BookBank.reimburse l + BookBank.borne l = bank.paid ∧
  overlap l + (bank.paid - overlap l) = bank.paid ∧
  (bank.linked = true → BookBank.credit l + BookBank.residual l ≤ last.afterPayments) ∧
  soldBalance g p days + stage.totals.discharged + stage.posting.applied +
    (netCredits stage - moved) + byHeir stage last + moved +
    overlap l + (last.afterPayments - overlap l) =
      (a.debts p.tender.contract).principal

theorem separate_read (base : reconciledBond g p a z days r ev qs ds c x e u m mode h k j early f t) :
    separateBooks g p a days c u h k f bank t := by
  obtain ⟨⟨l,s₁,a₁⟩,⟨b,s₂,a₂⟩,⟨stage,s₃,a₃⟩,account⟩ := t
  obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := base
  obtain ⟨d,_,_,cash,senior,junior,_,kept⟩ := all 0
  let ledger : BookBank.Ledger P := ⟨h.heir,c.buyer,contractId p,h.cut.day,account.afterPayments,bank⟩
  have law := BookBank.covered ledger
  have bound : overlap ledger ≤ account.afterPayments := Nat.min_le_left ..
  have other : overlap ledger ≤ bank.paid := Nat.min_le_right ..
  refine ⟨law.2.2.1,law.2.1,Nat.add_sub_of_le other,?_,?_⟩
  · intro linked
    rw [Nat.add_comm]
    exact BookBank.linked_bound ledger linked
  · change soldBalance g p days + stage.totals.discharged + stage.posting.applied +
      (netCredits stage - dischargedByBond p (finalPlan p c u k f) stage k) + byHeir stage account +
      dischargedByBond p (finalPlan p c u k f) stage k + overlap ledger +
      (account.afterPayments - overlap ledger) = (a.debts p.tender.contract).principal
    dsimp only at kept senior junior
    omega

def bankLaw :=
  reconciledBond g p a z days r ev qs ds c x e u m mode h k j early f t ∧
  BookBank.coherent (bankLedger p c h bank t) j.incoming rates v ∧
  separateBooks g p a days c u h k f bank t

theorem bank_exact (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    bankLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v ↔
      runClosing g p a z days r ev qs ds c x e u m mode h k f = some t ∧
      BookBank.inspected (bankLedger p c h bank t) j.incoming rates v := by
  rw [reconcile_exact g p a z days r ev qs ds c x e u m mode h k j early f ok iso ready,← BookBank.coherent_iff]
  exact ⟨fun law => ⟨law.1,law.2.1⟩,
    fun ⟨base,extra⟩ => ⟨base,extra,separate_read g p a z days r ev qs ds c x e u m mode h k j early f bank t base⟩⟩

theorem bank_unique (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) (t' : ClosingResult P) (v' : Award String P)
    (left : bankLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v)
    (right : bankLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t' v') :
    t = t' ∧ v = v' := by
  have same := reconcile_unique g p a z days r ev qs ds c x e u m mode h k j early f ok iso ready t t' left.1 right.1
  subst t'
  exact ⟨rfl,BookBank.award_unique _ _ _ _ _ left.2.1 right.2.1⟩

end Obligations.Audit.BookCash
