import Audit.BookDeriveCalendar
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def received : Recipe ⟨.performance,5⟩ := by
  rintro ⟨K,P,I,s,t,eq,eq_1,_⟩ a
  let p := (a.history.file.asOf a.cut.day).map fun r =>
    (r.after.debt t.contract,r.after.debt (DesignatedPayment.other t.contract),r.unapplied)
  refine ⟨p.toOption.map (fun z => RecipientConsistency.Outcome.mk
    (RecipientConsistency.waiting a.history a.cut.day)
    (RecipientConsistency.receivedAmount a.history.file.handover a.cut.day) z.1 z.2.1 z.2.2),fun valid => ?_⟩
  obtain ⟨y,w⟩ := RecipientConsistency.recipient_realizable (t:=t) a valid
  refine ⟨y,?_,w⟩
  let f := a.history.file
  have accounts : ∃ d e n, (RecipientConsistency.recipient (t := t)).derives a () () (.accounts d e n) := by
    cases h : f.handover.visibleCredit a.cut.day with
    | none =>
      refine ⟨f.opening.debt t.contract,f.opening.debt (DesignatedPayment.other t.contract),0,?_⟩
      simp [RecipientConsistency.recipient,RecipientPayment.PaymentFile.asOf,show a.history.file = f from rfl,h,Except.map]
    | some event => exact ⟨_,_,_,RecipientPayment.receivedGoesToDesignatedDebt f _ _ h⟩
  obtain ⟨d,e,n,h⟩ := accounts
  have g := w.2 () () (.accounts d e n) h
  change p = .ok (d,e,n) at h
  rw [h]
  apply congrArg some
  apply Eq.symm
  dsimp only
  cases y
  congr 1
  · exact w.2 () () (.waiting _) rfl
  · exact w.1.2.2.1
  · exact g.1
  · exact g.2.1
  · exact g.2.2

def paidByThird : Recipe ⟨.performance,6⟩ := by
  rintro ⟨K,P,I,s,t,eq,eq_1,_⟩ a
  let p := (a.history.payment.file.asOf a.cut.day).map fun r => (r.after.debt t.contract).principal
  refine ⟨p.toOption.map (fun z =>
    let m := ThirdPartyConsistency.acquired a.history.basis
      (a.history.payment.file.opening.debt t.contract).principal z
    ThirdPartyConsistency.Outcome.mk z m (ThirdPartyConsistency.payerClaim a.history.payment m)),fun valid => ?_⟩
  obtain ⟨y,w⟩ := ThirdPartyConsistency.payment_realizable (t:=t) a valid
  refine ⟨y,?_,w⟩
  let f := a.history.payment.file
  have posted : ∃ n, (ThirdPartyConsistency.paymentModel (t := t)).derives a () () (.seller n) := by
    cases h : f.handover.visibleCredit a.cut.day with
    | none =>
      refine ⟨(f.opening.debt t.contract).principal,?_⟩
      simp [ThirdPartyConsistency.paymentModel,RecipientPayment.PaymentFile.asOf,show a.history.payment.file = f from rfl,h,Except.map]
    | some event =>
      have result := RecipientPayment.receivedGoesToDesignatedDebt f _ _ h
      cases run : f.asOf a.cut.day with
      | error err => simp [run,Except.map] at result
      | ok receipt =>
        refine ⟨(receipt.after.debt t.contract).principal,?_⟩
        simp [ThirdPartyConsistency.paymentModel,show a.history.payment.file = f from rfl,run,Except.map]
  obtain ⟨n,h⟩ := posted
  have seller : y.sellerPrincipal = n := w.2 () () (.seller n) h
  have acquired := w.1.2.2.1
  rw [seller] at acquired
  have payer := w.1.1
  rw [acquired] at payer
  change p = .ok n at h
  rw [h]
  conv => rhs; change some (ThirdPartyConsistency.Outcome.mk y.sellerPrincipal y.acquiredPrincipal y.payerPosition)
  rw [seller,acquired,payer]
  rfl

end Obligations.Audit.BookDerive
