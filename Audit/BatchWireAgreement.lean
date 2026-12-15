import Audit.BatchWires

namespace Obligations.Audit.BatchWireAgreement
open Consistency Composition PaymentAllocation WireConsistency WireTransferParagraphs
open BatchTimeline BatchPayments BatchWires BatchSettlement
open PaymentDischargeConsistency (Account)
variable {P : Type} [DecidableEq P]
variable (t : Transfer P) (reading : Reading) (cut day : Nat)
  (ns : Notices P) (b : Ledger P) (r : Answer)

def matchesOpening :=
  let e := event t day
  ∀ l, Setoff.evaluate b ns e.stamp = .ok l →
    opening e.stamp e.stamp l e.payment.first = some t.prices.balances.first ∧
    opening e.stamp e.stamp l e.payment.second = some t.prices.balances.second

def statement := DesignatedTransferParagraphs.statement (paymentCase (view t reading cut) t.fee day).history

theorem same (prior : matchesOpening t day ns b)
    (ok : accepted ns b (event t day) r) :
    r = ((statement t reading cut day).shares,(statement t reading cut day).accounts) := by
  obtain ⟨l,_,run,⟨x,y,k,left,right,order,w⟩,_⟩ := ok
  obtain ⟨first,second⟩ := prior l run
  have a := Option.some.inj (left.symm.trans first)
  have c := Option.some.inj (right.symm.trans second)
  have d : (.only .first : Order) = k := Except.ok.inj order
  subst x; subst y; subst k
  have zero : r.1.second = 0 := w.1.1.2.2.2
  have used : r.1.total = min t.amount t.prices.balances.first := w.1.1.2.2.1
  have one : r.2 (.debt .first) + r.1.first = t.prices.balances.first := w.1.2.2.1 .first
  have two : r.2 (.debt .second) + r.1.second = t.prices.balances.second := w.1.2.2.1 .second
  have cash : r.2 .unapplied + r.1.total = t.amount := w.1.2.2.2
  simp only [Amounts.total,zero,Nat.add_zero] at used two cash
  have eq : r.1 = ⟨min t.amount t.prices.balances.first,0⟩ := by
    rw [← used,← zero]
  apply Prod.ext
  · simpa [statement,DesignatedTransferParagraphs.statement,paymentCase,view,DesignatedPayment.Accounts.debt,
      PaymentComponents.Debt.total] using eq
  · funext i
    cases i with
    | unapplied =>
      simp [statement,DesignatedTransferParagraphs.statement,paymentCase,view,DesignatedPayment.Accounts.debt,
        PaymentComponents.Debt.total]
      omega
    | debt side =>
      cases side <;> simp [statement,DesignatedTransferParagraphs.statement,paymentCase,view,
        DesignatedPayment.Accounts.debt,PaymentComponents.Debt.total,DesignatedPayment.other] <;> omega

def joint :=
  let a := view t reading cut
  let entry := statement t reading cut day
  Witness bank a (bankResult a) ∧ posting a t.fee = .posted day entry ∧
  Witness DesignatedTransferParagraphs.model (paymentCase a t.fee day) entry ∧
  r = (entry.shares,entry.accounts) ∧
  (bankResult a).debts = some (entry.transfer.result.remaining,a.history.opening.debt .second) ∧
  entry.transfer.debit = r.1.total + r.2 .unapplied + t.fee ∧
  ∃ l, Setoff.evaluate (write b (event t day) r) ns ⟨day,24⟩ = .ok l ∧
    opening ⟨day,24⟩ ⟨day,24⟩ l (event t day).payment.first = some entry.transfer.result.remaining.total ∧
    opening ⟨day,24⟩ ⟨day,24⟩ l (event t day).payment.second = some t.prices.balances.second

theorem agree (prior : matchesOpening t day ns b)
    (ok : accepted ns b (event t day) r) (known : visible t reading cut = some day) :
    joint t reading cut day ns b r := by
  obtain ⟨date,le⟩ := (visible_iff ..).mp known
  obtain ⟨wire,posted,settled,debts,_⟩ := posted_joint (view t reading cut) t.fee day
    (by simp [view,Surety.Moment.before]) date le
  have eq := same t reading cut day ns b r prior ok
  obtain ⟨_,l,_,_,eval,rows⟩ := ok
  have link := settled.1.1
  refine ⟨wire,posted,settled,eq,debts,?_,l,eval,?_,?_⟩
  · rw [eq]
    exact link.2.2.2.2
  · rw [eq] at rows
    exact rows.1.trans (congrArg some link.2.1)
  · rw [eq] at rows
    have h := rows.2.trans (congrArg some link.2.2.1)
    simpa [paymentCase,view,DesignatedPayment.Accounts.debt,DesignatedPayment.other,
      PaymentComponents.Debt.total] using h

end Obligations.Audit.BatchWireAgreement
