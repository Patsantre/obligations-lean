import Audit.ThirdPartyCalendar

namespace Obligations.Audit.ThirdPartyTitle
open RecipientPayment ThirdPartyPayment PaymentAllocation ThirdPartyReceipt ThirdPartyClaims
variable {K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]
variable (f : File t)

/-- Срез обычного денежного требования непосредственно при переходе.
Единица расчёта та же, что в квитанции. -/
def ledger : ClaimTransfer.File K P Unit where
  claim := ⟨(s.contract t.contract).id,s.buyer,s.seller,(),(initial f).principal,true,.ordinary⟩
  opening := effective f
  completeThrough := effective f
  opensBeforeEntries := true
  proposal := (funding f).proposal
  scope := {principal := .amount (principalPaid f)}

open ClaimTransfer in
theorem split (on : activates f) (pos : 0 < principalPaid f) :
    ∃ a, (ledger f).atTime (effective f) = .ok a ∧
      a.finding = .passed ∧ a.holder = f.payment.payer ∧
      a.holderBalance = amount f ∧ a.retained = (posted f).remaining.principal ∧
      a.discharged = 0 ∧ a.otherUnapplied = 0 ∧
      a.canStillPayOld = false ∧ a.atAgents = [] ∧ a.assigneeReceipts = [] := by
  have before : (effective f).before (effective f) = false := by simp [Surety.Moment.before]
  have eq : amount f = principalPaid f := by
    simp [amount,ThirdPartyConsistency.acquired,on.1,principalPaid]
  have bound : principalPaid f ≤ (initial f).principal := Nat.sub_le ..
  have total : principalPaid f + (posted f).remaining.principal = (initial f).principal := by
    have le : (posted f).remaining.principal ≤ (initial f).principal := PaymentComponents.remainingPrincipalBound ..
    unfold principalPaid
    omega
  have nonzero : (initial f).principal ≠ 0 := by omega
  have diff := Ne.symm f.payment.distinctFromCreditor
  have debtor := f.payment.distinctFromDebtor
  simp [ledger,funding,File.atTime,File.includesMove,File.paymentRows,rowsThrough,Account.opening,
    File.move,Proposal.atTime,Scope.divide,Portion.resolve,Division.forDestination,Account.afterAcquisition,
    Route.established,Finding.passes,Finding.protectsAssignorNotice,Account.holderBalance,
    before,diff,debtor,nonzero,Nat.min_eq_left bound,Nat.ne_of_gt pos,eq,
    pure,Except.pure,bind,Except.bind] <;> omega

theorem positive_iff : 0 < amount f ↔ activates f ∧ 0 < principalPaid f := by
  have cap : principalPaid f ≤ gross f := by rw [principal_exact]; omega
  unfold amount activates ThirdPartyConsistency.acquired
  cases f.basis <;> simp only [← show principalPaid f = (initial f).principal -
    (posted f).remaining.principal from rfl] <;> simp <;> omega

open ClaimTransferConsistency (credited sumFor)
open ThirdPartyCalendar in
theorem compatible (h : ThirdPartyClaims.History t Q R) (d : Surety.Moment)
    (o : ThirdPartyClaims.Outcome P I) (w : Snapshot h d o) :
    let v := (atDay h d).history.toFile
    (o.money.third.acquiredPrincipal = 0 ∧
      (h.basis ≠ .independentUncompensatedInterest ∨ taken h d = 0)) ∨
    (activates v ∧ 0 < taken h d ∧ ∃ a, (ledger v).atTime (effective v) = .ok a ∧
      a.finding = .passed ∧ a.holder = h.payment.payer ∧
      a.holderBalance = o.money.third.acquiredPrincipal ∧
      a.retained = o.money.third.sellerPrincipal ∧ a.discharged = 0 ∧
      ∀ xs, (credited a xs).holderBalance = o.money.third.acquiredPrincipal - sumFor false xs ∧
        (credited a xs).retained = o.money.third.sellerPrincipal - sumFor true xs ∧
        (credited a xs).otherUnapplied =
          (sumFor false xs - o.money.third.acquiredPrincipal) +
          (sumFor true xs - o.money.third.sellerPrincipal)) := by
  intro v
  obtain ⟨_,balance,acq⟩ := amounts h d o w
  have paid : principalPaid v = taken h d := principal_exact v
  have amt : amount v = o.money.third.acquiredPrincipal := by
    rw [acq]
    change ThirdPartyConsistency.acquired h.basis (initial v).principal
      (posted v).remaining.principal = right h d
    unfold right
    cases h.basis <;> first | rfl | exact paid
  by_cases zero : o.money.third.acquiredPrincipal = 0
  · left
    refine ⟨zero,?_⟩
    rw [acq] at zero
    cases b : h.basis <;> simp_all only [right,b] <;> simp_all
  right
  obtain ⟨on,pos⟩ := (positive_iff v).mp (by omega)
  obtain ⟨a,result,passed,holder,share,kept,dis,extra,_⟩ := split v on pos
  have seller : (posted v).remaining.principal = o.money.third.sellerPrincipal := by
    have e : (posted v).remaining.principal + principalPaid v = due h :=
      principalSplit _ _ _
    omega
  rw [amt] at share
  rw [seller] at kept
  refine ⟨on,by omega,a,result,passed,holder,share,kept,dis,?_⟩
  intro xs
  obtain ⟨l,r,u,_⟩ := ClaimTransferConsistency.credit_history a xs
  rw [share] at l
  rw [kept] at r
  rw [share,kept,extra,Nat.zero_add] at u
  exact ⟨l,r,u⟩

end Obligations.Audit.ThirdPartyTitle
