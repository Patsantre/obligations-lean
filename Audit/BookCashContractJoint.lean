import Audit.BookCashContract

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)
open ClaimTransfer.Priority
variable (x : Contest K P)
variable (e : Receipt K P)
open DebtAssumption
variable (out : Totals) (u : Shift K P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk K P)
variable (b : Running K P out.due) (v : Decision) (h : Estate K P)
variable (j : Attempt K P) (early : Refusal)

def secondPosition :=
  refusalOfTransfer g days j ∧
  ∃ o, refusalLaw g days early o ∧
    (o.stillDue = true ↔ s.second.dueDay ≤ g.horizon.cut.day ∧
      0 < (duty g days).source.claim.quantity) ∧
    (duty g days).source.claim.debtor = s.buyer ∧
    (duty g days).source.claim.creditor = s.seller ∧
    (duty g days).source.claim.quantity = ((days g.horizon.cut.day).debts .second).principal

theorem second_read (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    secondPosition g days j early := by
  obtain ⟨o,w⟩ := refusal g p a z days early ok iso
  exact ⟨failed_attempt g days j ready,o,w,w.2.1,rfl,rfl,rfl⟩

theorem complete_case (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j)
    (ans : Except StatutoryDebt.Issue (StatutoryDebt.Balance P Nat)) :
    estateRun g p a z days r ev qs ds c x e out u choice breach effect risk h = some (b,v,ans) ↔
      secondPosition g days j early ∧
      succession g p a z days r ev qs ds c x e out u choice breach effect risk b v h ans := by
  rw [estate_exact g p a z days r ev qs ds c x e out u choice breach effect risk b v h ok]
  exact ⟨fun law => ⟨second_read g p a z days j early ok iso ready,law⟩,And.right⟩

end Obligations.Audit.BookCash
