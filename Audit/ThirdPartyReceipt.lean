import Audit.ParagraphReview

/- Связь между получателем, плательщиком и распределением одного
наличного платежа по указанному договору. Срез на конец дня. -/
namespace Obligations.Audit.ThirdPartyReceipt
open Consistency RecipientPayment ThirdPartyPayment DesignatedPayment PaymentAllocation PaymentComponents
open PaymentDischargeConsistency
variable {K P I : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]

structure File (t : Tender s) extends ThirdPartyConsistency.History t where
  day : Nat
  request : Option Nat
  readyForProof : Bool
  instrument : K
  receiptId : K
  eventId : K

variable (f : File t)

def recipient : RecipientConsistency.History t :=
  ⟨f.payment.file,f.request,f.readyForProof⟩

def initial := f.payment.file.opening.debt t.contract
def otherOpening := f.payment.file.opening.debt (other t.contract)
def priority := (f.payment.file.opening.charges t.contract).priority
def gross := f.payment.file.handover.credited f.day
def posted := (initial f).settle (gross f) (priority f)
def principalPaid := (initial f).principal - (posted f).remaining.principal

def allocation : PaymentConsistency.History :=
  ⟨⟨(initial f).total,(otherOpening f).total⟩,gross f,.only .first⟩

private theorem unchanged (d : Debt) (c : OrdinaryPart) : d.setAmount c (d.amount c) = d := by
  cases c <;> rfl

theorem actual : ∃ r, f.payment.file.asOf f.day = .ok r ∧
    r.after.debt t.contract = (posted f).remaining ∧
    r.after.debt (other t.contract) = otherOpening f ∧ r.unapplied = (posted f).unapplied := by
  cases e : f.payment.file.handover.visibleCredit f.day with
  | none =>
    refine ⟨⟨f.payment.file.opening,0⟩,by simp [PaymentFile.asOf,e],?_,rfl,?_⟩
    all_goals
      have z : gross f = 0 := by simp [gross,Handover.credited,e]
      simp only [posted,z,initial,Debt.settle,Settlement.payPart,Nat.sub_zero,Nat.zero_sub,unchanged]
  | some event =>
    have h := receivedGoesToDesignatedDebt f.payment.file f.day event e
    cases v : f.payment.file.asOf f.day with
    | error => simp [v,Except.map] at h
    | ok r =>
      simp [v,Except.map] at h
      have cash : gross f = event.amount := by simp [gross,Handover.credited,e]
      exact ⟨r,rfl,by rw [posted,cash]; exact h.1,h.2.1,by rw [posted,cash]; exact h.2.2⟩

theorem principal_exact : principalPaid f = min (initial f).principal
    (gross f - PerformanceCostConsistency.earlier (initial f) (priority f) .principal) := by
  have eq := PerformanceCostConsistency.component_balance (initial f) (gross f) (priority f) .principal
  change (posted f).remaining.principal = (initial f).principal - _ at eq
  unfold principalPaid
  omega

theorem recipient_exact (a : Assessment (File t) Unit) (clock : a.history.day = a.cut.day)
    (o : RecipientConsistency.Outcome) (w : Composition.Witness RecipientConsistency.recipient
      ⟨recipient a.history,a.cut,a.knownThrough,()⟩ o) :
    o.credited = gross a.history ∧ o.designated = (posted a.history).remaining ∧
      o.otherDebt = otherOpening a.history ∧ o.excess = (posted a.history).unapplied := by
  obtain ⟨r,h,l,m,u⟩ := actual a.history
  rw [clock] at h
  have credit := w.2 () () (.credited (gross a.history)) (by rw [gross,clock]; rfl)
  have accounts := w.2 () () (.accounts (posted a.history).remaining (otherOpening a.history)
    (posted a.history).unapplied) (by
      change ((a.history.payment.file.asOf a.cut.day).map _) = _
      rw [h]; simp [Except.map,l,m,u])
  exact ⟨credit,accounts⟩

theorem third_exact (a : Assessment (File t) Unit) (clock : a.history.day = a.cut.day)
    (o : ThirdPartyConsistency.Outcome P I) (w : Composition.Witness ThirdPartyConsistency.paymentModel
      ⟨a.history.toHistory,a.cut,a.knownThrough,()⟩ o) :
    o.sellerPrincipal = (posted a.history).remaining.principal := by
  obtain ⟨r,h,l,_,_⟩ := actual a.history
  rw [clock] at h
  exact w.2 () () (.seller _) (by
    change ((a.history.payment.file.asOf a.cut.day).map _) = _
    rw [h]; simp [Except.map,l])

def effective : Surety.Moment :=
  ⟨(f.payment.file.handover.creditEvent.elim 0 AmountOnDay.day),0⟩

def funding : StatutoryFundingConsistency.Payment K P Unit :=
  let move : IndependentGuarantee.Cession.Move K P :=
    ⟨(s.contract t.contract).id,s.buyer,s.seller,f.payment.payer,effective f⟩
  let proposal : ClaimTransfer.Proposal K P :=
    {id := f.eventId,move,route := .byLaw .thirdPartyPayment true}
  ⟨proposal,f.instrument,f.receiptId,(),gross f,some (principalPaid f),(initial f).principal⟩

def activates := f.basis = .independentUncompensatedInterest ∧ gross f ≠ 0

theorem reached (positive : gross f ≠ 0) : (effective f).day ≤ f.day := by
  unfold gross Handover.credited Handover.visibleCredit at positive
  unfold effective
  cases h : f.payment.file.handover.creditEvent with
  | none => simp [h,Option.elim] at positive
  | some e =>
    by_cases ok : e.day ≤ f.day
    · exact ok
    · simp [h,ok,Option.elim] at positive

theorem funded (a : Assessment (File t) Unit) (clock : a.history.day = a.cut.day)
    (on : activates a.history) :
    Composition.Witness StatutoryFundingConsistency.model
      ⟨funding a.history,a.cut,a.knownThrough,()⟩
      (.ok (principalPaid a.history,(posted a.history).remaining.principal)) := by
  let v : Assessment (StatutoryFundingConsistency.Payment K P Unit) Unit :=
    ⟨funding a.history,a.cut,a.knownThrough,()⟩
  have whenPaid := reached _ on.2
  rw [clock] at whenPaid
  have valid : StatutoryFundingConsistency.model.admissible v := by
    refine ⟨?_,on.2⟩
    change a.cut.before (effective a.history) = false
    have zero : (effective a.history).withinDay = 0 := rfl
    simp [Surety.Moment.before,Nat.not_lt_of_le whenPaid,zero]
  obtain ⟨o,w⟩ := StatutoryFundingConsistency.funding_realizable v valid
  have eq : o = .ok (principalPaid a.history,(posted a.history).remaining.principal) := by
    apply (w.1.1 _).mpr
    have cap : principalPaid a.history ≤ gross a.history := by
      rw [principal_exact]; omega
    have le : (posted a.history).remaining.principal ≤ (initial a.history).principal :=
      remainingPrincipalBound ..
    refine ⟨_,rfl,cap,?_,Nat.le_refl _,.inl rfl⟩
    change principalPaid a.history + (posted a.history).remaining.principal = (initial a.history).principal
    unfold principalPaid
    omega
  exact eq ▸ w

end Obligations.Audit.ThirdPartyReceipt
