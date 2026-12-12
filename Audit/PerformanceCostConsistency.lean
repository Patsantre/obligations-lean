import Obligations.PerformanceCosts
import Obligations.Consistency

namespace Obligations.Audit.PerformanceCostConsistency
open PerformanceCosts PaymentComponents Consistency

/-- Отдельная комиссия уплачена банку должником. По каждому из трёх
компонентов уже установлен размер требования кредитора. -/
structure History where
  debt : Debt
  transfer : Transfer
  order : Priority
  received : Surety.Moment

/-- До первого компонента платёж доходит полностью, до второго и третьего
только за вычетом стоящих перед ними требований. -/
def earlier (d : Debt) (o : Priority) (c : OrdinaryPart) : Nat :=
  if c = o.first then 0 else if c = o.second then d.amount o.first
  else d.amount o.first + d.amount o.second

theorem component_balance (d : Debt) (paid : Nat) (o : Priority) (c : OrdinaryPart) :
    (d.settle paid o).remaining.amount c = d.amount c - (paid - earlier d o c) := by
  obtain ⟨first,second,third,h⟩ := o
  obtain ⟨_,_,_⟩ := h
  cases first <;> cases second <;> cases third <;> try contradiction
  all_goals cases c <;> simp [earlier, Debt.settle, Settlement.payPart, Debt.setAmount,
    Debt.amount, Nat.sub_sub]

open DesignatedPayment PaymentAllocation

/-- Та же формула для проводки по номеру договора в общем журнале продаж. -/
theorem posted_component {Id Party Item : Type} [DecidableEq Id] {sales : Sales Id Party Item}
    (a : Accounts sales) (id : Id) (day : Nat) (side : Side) (t : Transfer)
    (identified : sales.lookup id = some side) (c : OrdinaryPart) :
    (t.post a id day).map (fun r => (r.after.debt side).amount c) =
      .ok ((a.debt side).amount c - (t.receivedBySeller -
        earlier (a.debt side) (a.charges side).priority c)) := by
  have posted := designatedResult a id day t.receivedBySeller side identified
  unfold Transfer.post
  cases result : a.payById id day t.receivedBySeller with
  | error e => simp [result, Except.map] at posted
  | ok r =>
    simp [result, Except.map] at posted
    simp [Except.map, posted.1, component_balance]

structure Outcome where
  debit : Nat
  fee : Nat
  result : Settlement

inductive Claim where
  | fee | debit | remaining (c : OrdinaryPart) | delayInterest | surplus

def transferModel : Model History Unit Unit Claim Nat Outcome where
  admissible a := a.knownThrough.before a.cut = false ∧ a.cut.before a.history.received = false
  possible a o :=
    let h := a.history
    o.debit = h.transfer.debited ∧
    o.debit = h.transfer.receivedBySeller + o.fee ∧
    o.result.remaining.total + o.debit = h.debt.total + o.result.unapplied + o.fee ∧
    o.result.remaining.delayInterest = h.debt.delayInterest -
      (h.transfer.receivedBySeller - (h.debt.costs + h.debt.useInterest + h.debt.principal)) ∧
    o.result.unapplied = h.transfer.receivedBySeller - h.debt.total ∧
    ∀ c, o.result.remaining.amount c = h.debt.amount c -
      (h.transfer.receivedBySeller - earlier h.debt h.order c)
  derives a _ c n :=
    let h := a.history
    let s := h.debt.settle h.transfer.receivedBySeller h.order
    n = match c with
      | .fee => h.transfer.senderBankFee
      | .debit => h.transfer.debited
      | .remaining p => s.remaining.amount p
      | .delayInterest => s.remaining.delayInterest
      | .surplus => s.unapplied
  satisfies o c n := n = match c with
    | .fee => o.fee
    | .debit => o.debit
    | .remaining p => o.result.remaining.amount p
    | .delayInterest => o.result.remaining.delayInterest
    | .surplus => o.result.unapplied
  gap _ _ := False

theorem transfer_realizable : JointlyRealizable transferModel := by
  intro a _
  let h := a.history
  let t := h.transfer
  let s := h.debt.settle t.receivedBySeller h.order
  have conserve := settlementConserves h.debt t.receivedBySeller h.order
  obtain ⟨delay,surplus⟩ := lastInLine h.debt t.receivedBySeller h.order
  refine ⟨⟨t.debited,t.senderBankFee,s⟩, ⟨rfl,rfl,?_,delay,surplus,component_balance _ _ _⟩, ?_⟩
  · change s.remaining.total + (t.receivedBySeller + t.senderBankFee) =
      h.debt.total + s.unapplied + t.senderBankFee
    change s.remaining.total + t.receivedBySeller = h.debt.total + s.unapplied at conserve
    omega
  · intro _ c n claim
    cases c <;> exact claim

theorem transfer_compatible : Compatible transferModel :=
  joint_implies_compatible _ transfer_realizable

end Obligations.Audit.PerformanceCostConsistency
