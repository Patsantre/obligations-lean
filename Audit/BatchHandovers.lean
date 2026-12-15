import Audit.BatchTiming
import Audit.ThirdPartyTitle

namespace Obligations.Audit.BatchHandovers
open Consistency Composition PaymentAllocation RecipientPayment ThirdPartyReceipt
open BatchTimeline BatchPayments BatchSettlement
open PaymentDischargeConsistency (combined reconciled)
structure Cash (P Q R : Type) where
  sales : Sales String P Unit
  firstDuty : String
  secondDuty : String
  recipient : P
  proof : ProperRecipient.Presentation
  history : ThirdPartyClaims.History (⟨.first,recipient,proof⟩ : Tender sales) Q R

variable {P Q R : Type} [DecidableEq P] (c : Cash P Q R)

def assessment := ThirdPartyCalendar.atDay c.history ⟨c.history.day,24⟩
def balances := c.history.payment.file.opening.prices.balances
def amount := gross c.history.toFile

def event : Event P :=
  ⟨⟨c.history.day,24⟩,
    ⟨⟨c.sales.first.id,c.firstDuty,c.sales.buyer,c.sales.seller⟩,
      ⟨c.sales.second.id,c.secondDuty,c.sales.buyer,c.sales.seller⟩,
      c.sales.distinct,rfl,rfl,
      ⟨.dated c.sales.first.dueDay c.sales.second.dueDay,c.sales.first.security,c.sales.second.security,
        fun _ => false,.atPayment .first⟩,amount c⟩⟩

/-- Дата проводки определяется юридическим зачислением. Проверяем
отдельно обе исходные цены и отсутствие дополнительных начислений. -/
def valid :=
  c.history.payment.internalBasis = c.history.basis.internal ∧
  c.history.payment.file.opening.first = {} ∧ c.history.payment.file.opening.second = {} ∧
  c.history.payment.file.handover.creditEvent = some ⟨c.history.day,amount c⟩ ∧ 0 < amount c

theorem admissible (h : valid c) : ThirdPartyClaims.valid (assessment c) := by
  refine ⟨⟨by change (event c).stamp.before (event c).stamp = false; simp [Surety.Moment.before],rfl,h.1⟩,?_⟩
  have pos := h.2.2.2.2
  change c.history.payment.file.handover.cash.day ≤ c.history.day
  apply Nat.le_of_not_lt
  intro early
  have no := RecipientConsistency.beforeCash _ _ early
  simp [amount,gross,Handover.credited,no] at pos

theorem amounts (h : valid c) :
    initial c.history.toFile = ⟨0,0,(balances c).first,0⟩ ∧
    otherOpening c.history.toFile = ⟨0,0,(balances c).second,0⟩ ∧
    (posted c.history.toFile).remaining.principal = (balances c).first - amount c := by
  have one : initial c.history.toFile = ⟨0,0,(balances c).first,0⟩ := by
    change c.history.payment.file.opening.debt .first = _
    simp [DesignatedPayment.Accounts.debt,h.2.1,balances]
  have two : otherOpening c.history.toFile = ⟨0,0,(balances c).second,0⟩ := by
    change c.history.payment.file.opening.debt .second = _
    simp [DesignatedPayment.Accounts.debt,h.2.2.1,balances]
  have rank : priority c.history.toFile = PaymentComponents.statutory := by
    change c.history.payment.file.opening.first.priority = _
    rw [h.2.1]
  refine ⟨one,two,?_⟩
  rw [posted,one,rank]
  simp [amount,PaymentComponents.Debt.settle,PaymentComponents.statutory,PaymentComponents.Settlement.payPart,
    PaymentComponents.Debt.amount,PaymentComponents.Debt.setAmount]

variable (ns : Notices P) (b : Ledger P) (r : Answer)

def aligned := ∀ l, Setoff.evaluate b ns (event c).stamp = .ok l →
  opening (event c).stamp (event c).stamp l (event c).payment.first = some (balances c).first ∧
  opening (event c).stamp (event c).stamp l (event c).payment.second = some (balances c).second

theorem receipt (prior : aligned c ns b) (ok : accepted ns b (event c) r) :
    Witness combined (⟨⟨balances c,amount c,.only .first⟩,(event c).stamp,(event c).stamp,()⟩) r := by
  obtain ⟨l,_,run,⟨x,y,k,left,right,order,w⟩,_⟩ := ok
  have a := Option.some.inj (left.symm.trans (prior l run).1)
  have d := Option.some.inj (right.symm.trans (prior l run).2)
  have z : (.only .first : Order) = k := Except.ok.inj order
  subst x; subst y; subst k
  exact w

variable (o : ThirdPartyClaims.Outcome P Unit)

private theorem uniquePair (a : Assessment PaymentConsistency.History Unit)
    (x y : Answer) (w : Witness combined a x)
    (dist : Witness PaymentConsistency.distribution (PaymentDischargeConsistency.forDistribution a) y.1)
    (settled : Witness PaymentDischargeConsistency.settlement a y.2) : x = y := by
  obtain ⟨i,hi,xi⟩ := w.1.2.1
  obtain ⟨j,hj,yj⟩ := settled.1
  cases a.history.order.shares_unique _ _ _ _ hi hj
  exact Prod.ext (a.history.order.shares_unique _ _ _ _ w.1.1 dist.1) (xi.trans yj.symm)

theorem agree (h : valid c) (prior : aligned c ns b) (ok : accepted ns b (event c) r)
    (w : Witness ThirdPartyClaims.model (assessment c) o) :
    r = (o.money.shares,o.money.accounts) ∧
    o.money.received.credited = amount c ∧
    o.money.third.sellerPrincipal = r.2 (.debt .first) ∧
    o.money.third.acquiredPrincipal = ThirdPartyConsistency.acquired c.history.basis
      (balances c).first (r.2 (.debt .first)) ∧
    o.money.received.excess = r.2 .unapplied := by
  obtain ⟨link,parts⟩ := (Family.witness_iff ..).mp w
  have allocated := parts (.paid .designation) trivial
  have discharged := parts (.paid .discharge) trivial
  have pair := receipt c ns b r prior ok
  have same : ThirdPartyBook.book (ThirdPartyClaims.payment (assessment c)) =
      (⟨⟨balances c,amount c,.only .first⟩,(event c).stamp,(event c).stamp,()⟩ :
        Assessment PaymentConsistency.History Unit) := by
    change (⟨allocation c.history.toFile,_,_,()⟩ : Assessment PaymentConsistency.History Unit) = _
    rw [allocation,(amounts c h).1,(amounts c h).2.1]
    simp [PaymentComponents.Debt.total]
    exact ⟨rfl,rfl,rfl⟩
  have dist : Witness PaymentConsistency.distribution
      (PaymentDischargeConsistency.forDistribution (ThirdPartyBook.book (ThirdPartyClaims.payment (assessment c))))
      o.money.shares := allocated
  have settled : Witness PaymentDischargeConsistency.settlement
      (ThirdPartyBook.book (ThirdPartyClaims.payment (assessment c))) o.money.accounts := discharged
  rw [same] at dist settled
  have eq := uniquePair _ r (o.money.shares,o.money.accounts) pair dist settled
  subst r
  have m := link.1
  have seller : o.money.third.sellerPrincipal = (posted c.history.toFile).remaining.principal :=
    m.2.2.1.trans (congrArg PaymentComponents.Debt.principal m.2.1)
  have balance : o.money.accounts (.debt .first) = (balances c).first - amount c := by
    have used : o.money.shares.total = min (amount c) (balances c).first := pair.1.1.2.2.1
    have zero : o.money.shares.second = 0 := pair.1.1.2.2.2
    have left : o.money.accounts (.debt .first) + o.money.shares.first = (balances c).first :=
      pair.1.2.2.1 .first
    simp only [Amounts.total,zero,Nat.add_zero] at used
    omega
  have agreed := seller.trans ((amounts c h).2.2.trans balance.symm)
  refine ⟨rfl,m.1,agreed,?_,m.2.2.2.2.2.1.symm⟩
  rw [link.2.2.1]
  change ThirdPartyClaims.amount c.history.toFile = _
  rw [ThirdPartyClaims.amount,(amounts c h).1,← seller,agreed]

def report :=
  Witness ThirdPartyClaims.model (assessment c) o ∧
  r = (o.money.shares,o.money.accounts) ∧
  o.money.received.credited = amount c ∧
  o.money.third.sellerPrincipal = r.2 (.debt .first) ∧
  o.money.third.acquiredPrincipal = ThirdPartyConsistency.acquired c.history.basis
    (balances c).first (r.2 (.debt .first)) ∧
  o.money.received.excess = r.2 .unapplied ∧
  (∀ q, o.defence q ↔ o.money.third.acquiredPrincipal ≠ 0 ∧ q.claimant = c.history.payment.payer ∧
    q.respondent = c.sales.buyer ∧
    q.requested = .perform (SaleAct.fromKopecks o.money.third.acquiredPrincipal) ∧
    (c.history.event.apply c.history.facts).PassesTwoChecks) ∧
  (∃ l, Setoff.evaluate (write b (event c) r) ns (event c).stamp = .ok l ∧
    opening (event c).stamp (event c).stamp l (event c).payment.first = some o.money.third.sellerPrincipal)

theorem realize (h : valid c) (prior : aligned c ns b) (ok : accepted ns b (event c) r) :
    ∃ out, report c ns b r out := by
  obtain ⟨out,w⟩ := ThirdPartyClaims.jointly_realizable _ (admissible c h)
  obtain ⟨pair,credit,seller,transfer,excess⟩ := agree c ns b r out h prior ok w
  obtain ⟨_,l,_,_,eval,rows⟩ := ok
  have defence := ((Family.witness_iff ..).mp w).1.2.2.2.2
  exact ⟨out,w,pair,credit,seller,transfer,excess,defence,l,eval,rows.1.trans (congrArg some seller.symm)⟩

theorem principal (prior : aligned c ns b) (ok : accepted ns b (event c) r)
    (w : report c ns b r o) :
    o.money.third.sellerPrincipal + r.1.first = (balances c).first ∧
    r.1.first + o.money.received.excess = amount c ∧
    (c.history.basis = .independentUncompensatedInterest →
      o.money.third.acquiredPrincipal = r.1.first) ∧
    (c.history.basis ≠ .independentUncompensatedInterest →
      o.money.third.acquiredPrincipal = 0) := by
  obtain ⟨_,_,_,seller,acq,excess,_⟩ := w
  have pair := receipt c ns b r prior ok
  have one : r.2 (.debt .first) + r.1.first = (balances c).first := pair.1.2.2.1 .first
  have cash : r.2 .unapplied + r.1.total = amount c := pair.1.2.2.2
  have zero : r.1.second = 0 := pair.1.1.2.2.2
  simp only [Amounts.total,zero,Nat.add_zero] at cash
  rw [seller,acq,excess]
  refine ⟨one,by omega,?_,?_⟩
  · intro basis
    simp only [basis,ThirdPartyConsistency.acquired]
    omega
  · cases c.history.basis <;> simp [ThirdPartyConsistency.acquired]

theorem unbound (stranger : c.recipient ≠ c.sales.seller)
    (no : c.history.payment.file.handover.authority.bindsCreditor = false)
    (h : valid c) :
    ∃ p, c.history.payment.file.handover.reachedSeller = some p ∧
      p.day = c.history.day ∧ p.amount = amount c := by
  have credit := h.2.2.2.1
  rw [onlyWhatReachesSeller c.history.payment.file.handover stranger no] at credit
  cases e : c.history.payment.file.handover.reachedSeller with
  | none => simp [e] at credit
  | some p =>
    rw [e] at credit
    have pair := Option.some.inj credit
    exact ⟨p,rfl,congrArg AmountOnDay.day pair,congrArg AmountOnDay.amount pair⟩

end Obligations.Audit.BatchHandovers
