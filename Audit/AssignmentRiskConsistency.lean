import Obligations.AssignmentPriority
import Obligations.Consistency

namespace Obligations.Audit.AssignmentRiskConsistency
open ClaimTransfer Priority Consistency

structure History (K P I : Type) where
  right : K
  assignor : P
  payment : Payment P I
  first : Grant K P
  laterGrants : List (Grant K P)
  facts : List (Knowledge K P)
  complete : Surety.Moment

variable [DecidableEq K] [DecidableEq P]

private def relevant (h : History K P I) (known : Surety.Moment) (k : Knowledge K P) :=
  k.right == h.right && k.firstDeal == h.first.deal && !known.before k.provedOn &&
    (k.actor == h.assignor || k.actor == h.payment.recipient)

private def records (h : History K P I) (known : Surety.Moment) :=
  h.facts.filter (relevant h known)

private def supported (h : History K P I) (paid known : Surety.Moment) : Prop :=
  h.payment.recipient ≠ h.first.recipient ∧ (∃ g ∈ h.laterGrants, g.recipient = h.payment.recipient) ∧
  h.complete.before paid = false ∧
  ∀ k ∈ records h known, (k.fromTime.before h.first.time || k.provedOn.before k.fromTime) = false

private def bears (h : History K P I) (paid known : Surety.Moment) (party : P) : Prop :=
  ∃ k ∈ h.facts, relevant h known k = true ∧ k.actor = party ∧ paid.before k.fromTime = false

private def result (h : History K P I) (paid known : Surety.Moment) : Risk K P :=
  let check := fun p => (records h known).any (fun k => k.actor == p && !paid.before k.fromTime)
  ⟨h.first,h.payment.recipient,h.payment.quantity,check h.assignor,check h.payment.recipient⟩

private theorem check_iff (h : History K P I) (paid known : Surety.Moment) (party : P) :
    (records h known).any (fun k => k.actor == party && !paid.before k.fromTime) = true ↔
      bears h paid known party := by
  simp [records,bears,List.any_eq_true,List.mem_filter,and_assoc]

theorem payment_risk (h : History K P I) (paid known : Surety.Moment) (ok : supported h paid known) :
    (Order.mk (some h.first) h.laterGrants).paymentRisk h.right h.assignor h.payment paid h.facts h.complete known =
      .ok (some (result h paid known)) := by
  obtain ⟨diff,later,complete,valid⟩ := ok
  have wrong : (records h known).any (fun k => k.fromTime.before h.first.time || k.provedOn.before k.fromTime) = false := by
    cases b : (records h known).any _ with
    | false => rfl
    | true =>
      obtain ⟨k,mem,bad⟩ := List.any_eq_true.mp b
      exact Bool.noConfusion ((valid k mem).symm.trans bad)
  have later' : h.laterGrants.any (fun g => g.recipient == h.payment.recipient) = true := by
    simpa [List.any_eq_true] using later
  unfold records relevant at wrong
  simp [Order.paymentRisk,diff,later',complete,wrong,result,records,relevant,pure,Except.pure]
  rfl

/-- Расчёт по выписке о платеже и установленному результату конкуренции уступок. -/
theorem receipt_risk [DecidableEq I] (race : Race K P I) (h : History K P I) (receipt : K)
    (cut known : Surety.Moment) (rows : List (Entry K (Posting K P I))) (row : Entry K (Posting K P I))
    (current : known.before cut = false) (covered : race.history.register.completeThrough.before known = false)
    (ledger : rowsThrough race.right.claim.id race.right.available cut race.history.payments true = .ok rows)
    (found : rows.find? (fun e => e.id == receipt) = some row)
    (cash : row.event = .pay h.payment ∨ row.event = .payAllocated h.payment 0)
    (payer : h.payment.payer = race.right.claim.debtor) (item : h.payment.item = race.right.claim.item)
    (amount : h.payment.quantity ≠ 0) (direct : h.payment.representsHolder = false)
    (priority : race.atTime row.time known = .ok ⟨some h.first,h.laterGrants⟩)
    (right : race.right.claim.id = h.right) (party : race.right.claim.creditor = h.assignor)
    (valid : supported h row.time known) :
    race.riskAt receipt h.facts h.complete cut known = .ok (some (result h row.time known)) := by
  rcases cash with cash | cash <;>
    simpa [Race.riskAt,current,covered,ledger,found,cash,payer,item,amount,direct,priority,party,
      bind,Except.bind,Except.mapError,pure,Except.pure,← right] using
      (payment_risk h row.time known valid)

inductive Finding (K P : Type) where
  | report (r : Except Problem (Option (Risk K P)))
  | assignor (value : Bool)
  | recipient (value : Bool)

def model (K P I : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P I) Unit Unit Unit (Finding K P) (Risk K P) where
  admissible a := supported a.history a.cut a.knownThrough
  possible a r := let h := a.history
    r.earlier = h.first ∧ r.paidTo = h.payment.recipient ∧ r.amountPaid = h.payment.quantity ∧
    (r.assignorBears = true ↔ bears h a.cut a.knownThrough h.assignor) ∧
    (r.recipientBears = true ↔ bears h a.cut a.knownThrough h.payment.recipient)
  derives a _ _ f := let h := a.history
    match f with
    | .report r => r = (Order.mk (some h.first) h.laterGrants).paymentRisk h.right h.assignor h.payment
        a.cut h.facts h.complete a.knownThrough
    | .assignor v => (v = true ↔ bears h a.cut a.knownThrough h.assignor)
    | .recipient v => (v = true ↔ bears h a.cut a.knownThrough h.payment.recipient)
  satisfies o _ f := match f with
    | .report r => r = .ok (some o)
    | .assignor v => v = o.assignorBears
    | .recipient v => v = o.recipientBears
  gap _ _ := False

theorem risk_realizable : JointlyRealizable (model K P I) := by
  intro a valid
  let h := a.history
  have old := check_iff h a.cut a.knownThrough h.assignor
  have later := check_iff h a.cut a.knownThrough h.payment.recipient
  refine ⟨result h a.cut a.knownThrough,⟨rfl,rfl,rfl,old,later⟩,?_⟩
  intro _ _ f rule
  cases f with
  | report _ => exact rule.trans (payment_risk h _ _ valid)
  | assignor v => exact Bool.eq_iff_iff.mpr (rule.trans old.symm)
  | recipient v => exact Bool.eq_iff_iff.mpr (rule.trans later.symm)

theorem risk_compatible : Compatible (model K P I) := joint_implies_compatible _ risk_realizable

theorem admissible_of_result (h : History K P I) (paid known : Surety.Moment) (r : Risk K P)
    (got : (Order.mk (some h.first) h.laterGrants).paymentRisk h.right h.assignor h.payment
      paid h.facts h.complete known = .ok (some r)) :
    (model K P I).admissible ⟨h,paid,known,()⟩ := by
  simp only [Order.paymentRisk,bind,Except.bind,pure,Except.pure] at got
  split at got
  · cases got
  rename_i other
  split at got
  · contradiction
  rename_i full
  split at got
  · contradiction
  rename_i good
  simp [List.any_eq_true] at other full
  refine ⟨other.1,other.2,full,?_⟩
  intro k m
  cases e : k.fromTime.before h.first.time || k.provedOn.before k.fromTime with
  | false => rfl
  | true => exact False.elim (good (List.any_eq_true.mpr ⟨k,m,e⟩))

end Obligations.Audit.AssignmentRiskConsistency
