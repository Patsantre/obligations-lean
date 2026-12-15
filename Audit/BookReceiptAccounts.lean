import Audit.BookReceiptRisk
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

open DesignatedPayment PaymentComponents
variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (History t) Unit)
local notation "f" => a.history.file
local notation "d" => a.cut.day

private theorem restore (x : Debt) (c : OrdinaryPart) : x.setAmount c (x.amount c) = x := by
  cases c <;> rfl

def accounts (t : Tender s) (opening : Accounts s) (n : Nat) (wait : Bool) : Outcome :=
  let v := (opening.debt t.contract).settle n (opening.charges t.contract).priority
  ⟨wait,n,v.remaining,opening.debt (other t.contract),v.unapplied⟩

def exactOutcome := accounts t (f).opening ((f).handover.credited d) (waiting a.history d)

theorem forced (o : Outcome) (w : Witness recipient a o) : o = exactOutcome a := by
  have wait : o.waiting = waiting a.history d := w.2 () () (.waiting _) rfl
  have cr : o.credited = (f).handover.credited d := w.2 () () (.credited _) rfl
  let v := ((f).opening.debt t.contract).settle ((f).handover.credited d)
    ((f).opening.charges t.contract).priority
  have eq : o.designated = v.remaining ∧ o.otherDebt = (f).opening.debt (other t.contract) ∧
      o.excess = v.unapplied := by
    apply w.2 () () (.accounts v.remaining ((f).opening.debt (other t.contract)) v.unapplied)
    change (((f).asOf d).map _) = _
    cases e : (f).handover.visibleCredit d with
    | none =>
      simp [v,PaymentFile.asOf,Handover.credited,e,Except.map,Debt.settle,Settlement.payPart,restore]
    | some x =>
      have h := receivedGoesToDesignatedDebt f d x e
      simpa [v,Handover.credited,e] using h
  rcases o with ⟨x,y,z,u,q⟩
  simp only at wait cr eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  subst x y
  rfl

theorem solution (ok : recipient.admissible a) (o : Outcome) :
    Witness recipient a o ↔ o = exactOutcome a := by
  obtain ⟨z,w⟩ := recipient_realizable a ok
  exact ⟨forced a o,fun e => (e.symm ▸ ((forced a z w) ▸ w : Witness recipient a (exactOutcome a)))⟩

end Obligations.Audit.BookReceipt
