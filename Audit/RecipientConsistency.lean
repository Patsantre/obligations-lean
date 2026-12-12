import Obligations.Consistency
import Obligations.RecipientPayment

namespace Obligations.Audit.RecipientConsistency
open ProperRecipient RecipientPayment PaymentAllocation DesignatedPayment PaymentComponents Consistency

variable {K P I : Type} {s : Sales K P I} {t : Tender s}

structure History (t : Tender s) where
  file : PaymentFile t
  requested : Option Nat
  readyOnlyForProof : Bool

structure Outcome where
  waiting : Bool
  credited : Nat
  designated : Debt
  otherDebt : Debt
  excess : Nat

inductive Finding where
  | waiting (b : Bool)
  | credited (n : Nat)
  | accounts (designated otherDebt : Debt) (excess : Nat)

/-- Конец дня. После передачи именно этих денег период удержания окончен. -/
def waiting (h : History t) (day : Nat) :=
  decide (day < h.file.handover.cash.day) &&
    t.proof.waitExcused day h.requested h.readyOnlyForProof

variable [DecidableEq K] [DecidableEq P]

/-- Независимый расчёт по тому, до кого фактически дошли деньги к дате среза. -/
def receivedAmount (h : Handover t) (day : Nat) : Nat :=
  if t.recipient = s.seller ∨ h.authority.bindsCreditor = true then
    if h.cash.day ≤ day then h.cash.amount else 0
  else match h.reachedSeller with
    | none => 0
    | some onward => if onward.day ≤ day then onward.amount else 0

theorem credit_matches_receipt (h : Handover t) (day : Nat) :
    h.credited day = receivedAmount h day := by
  by_cases proper : t.recipient = s.seller ∨ h.authority.bindsCreditor = true
  · by_cases visible : h.cash.day ≤ day <;>
      simp [receivedAmount,Handover.credited,Handover.visibleCredit,Handover.creditEvent,proper,visible]
  · cases e : h.reachedSeller with
    | none => simp [receivedAmount,Handover.credited,Handover.visibleCredit,Handover.creditEvent,proper,e]
    | some onward =>
      by_cases visible : onward.day ≤ day <;>
        simp [receivedAmount,Handover.credited,Handover.visibleCredit,Handover.creditEvent,proper,e,visible]

def recipient : Model (History t) Unit Unit Unit Finding Outcome where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let h := a.history
    let day := a.cut.day
    let f := h.file
    (o.waiting = true ↔ day < f.handover.cash.day ∧ h.readyOnlyForProof = true ∧
      byDay h.requested day = true ∧ t.proof.proofOutstanding day = true) ∧
    (o.waiting = true → o.credited = 0) ∧
    o.credited = receivedAmount f.handover day ∧
    o.credited ≤ f.handover.cash.amount ∧
    o.otherDebt = f.opening.debt (other t.contract) ∧
    o.designated.total + o.credited = (f.opening.debt t.contract).total + o.excess
  derives a _ _ finding := match finding with
    | .waiting b => waiting a.history a.cut.day = b
    | .credited n => a.history.file.handover.credited a.cut.day = n
    | .accounts d e n => ((a.history.file.asOf a.cut.day).map fun r =>
        (r.after.debt t.contract, r.after.debt (other t.contract), r.unapplied)) = .ok (d,e,n)
  satisfies o _ finding := match finding with
    | .waiting b => o.waiting = b
    | .credited n => o.credited = n
    | .accounts d e n => o.designated = d ∧ o.otherDebt = e ∧ o.excess = n
  gap _ _ := False

theorem beforeCash (h : Handover t) (day : Nat) (early : day < h.cash.day) :
    h.visibleCredit day = none := by
  unfold Handover.visibleCredit Handover.creditEvent
  split
  · simp [Nat.not_le_of_lt early]
  · cases h.reachedSeller with
    | none => rfl
    | some onward =>
      have later := onward.afterHandover
      have tooEarly : ¬ onward.day ≤ day := by omega
      simp [tooEarly]

theorem recipient_realizable : JointlyRealizable (recipient (t := t)) := by
  intro a _
  let f := a.history.file
  let day := a.cut.day
  let credit := f.handover.credited day
  let d := f.opening.debt t.contract
  let otherDebt := f.opening.debt (other t.contract)
  have receipt : ∃ after excess, ((f.asOf day).map fun r =>
      (r.after.debt t.contract,r.after.debt (other t.contract),r.unapplied)) =
        .ok (after,otherDebt,excess) ∧ after.total + credit = d.total + excess := by
    cases hv : f.handover.visibleCredit day with
    | none =>
      exact ⟨d,0,by simp [PaymentFile.asOf,hv,Except.map,d,otherDebt],
        by simp [credit,Handover.credited,hv]⟩
    | some event =>
      let order := (f.opening.charges t.contract).priority
      let result := d.settle event.amount order
      refine ⟨result.remaining,result.unapplied,receivedGoesToDesignatedDebt _ _ _ hv,?_⟩
      simpa [credit,Handover.credited,hv,result] using settlementConserves d event.amount order
  obtain ⟨after,excess,posted,conserved⟩ := receipt
  refine ⟨⟨waiting a.history day,credit,after,otherDebt,excess⟩,
    ⟨?_,?_,credit_matches_receipt _ _,atMostCashHandedOver _ _,rfl,conserved⟩,?_⟩
  · simp [waiting,Presentation.waitExcused,day,and_assoc]
  · intro withheld
    have early : day < f.handover.cash.day := by
      change waiting a.history day = true at withheld
      simp only [waiting, Bool.and_eq_true, decide_eq_true_eq] at withheld
      exact withheld.1
    simp [credit,Handover.credited,beforeCash _ _ early]
  · intro _ _ finding proof
    cases finding with
    | waiting | credited => exact proof
    | accounts x y n =>
      change ((f.asOf day).map _) = .ok (x,y,n) at proof
      rw [posted] at proof
      simpa using proof

theorem recipient_compatible : Compatible (recipient (t := t)) :=
  joint_implies_compatible _ recipient_realizable

end Obligations.Audit.RecipientConsistency
