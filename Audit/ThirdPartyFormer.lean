import Audit.ThirdPartyTitle
import Audit.FormerCreditorPayment

namespace Obligations.Audit.ThirdPartyFormer
open ClaimTransfer FormerCreditorPayment ThirdPartyTitle ThirdPartyClaims Consistency
open RecipientPayment PaymentAllocation ThirdPartyReceipt
variable {K P I : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]
variable (f : ThirdPartyReceipt.File t)

def notified (ns : List (Notice K P)) (ps : List (TransferProof K P)) :=
  {ledger f with notices := ns, proofs := ps}

def permitsOld (n : NoticeResult) :=
  decide (n.state = .absent) || decide (n.state = .oldAgain)

/-- Проводки идут в переданном порядке. Проверка дат пересылок и
уникальности документов лежит за пределами расчёта остатков. -/
theorem forwarded (positive : 0 < amount f) (parties : s.buyer ≠ s.seller)
    (ns : List (Notice K P)) (ps : List (TransferProof K P))
    (id : K) (time : Surety.Moment) (cash : Nat) (paid : cash ≠ 0)
    (reports : List NoticeResult) (b : Bool)
    (read : noticeResults ns (funding f).proposal time ps = .ok reports)
    (nonempty : reports ≠ []) (all : ∀ n ∈ reports, permitsOld n = b) :
    let book := notified f ns ps
    let row : Entry K (Posting K P Unit) := ⟨(s.contract t.contract).id,id,time,
      .payAllocated ⟨s.buyer,s.seller,(),cash,false⟩ 0⟩
    ∃ a, (ledger f).atTime (effective f) = .ok a ∧
      ∃ r : Receipt book a, r.id = id ∧ r.time = time ∧ r.cash = cash ∧
      (∃ o, Composition.Witness (FormerCreditorPayment.model K P Unit)
        ⟨⟨book,a,r⟩,time,time,()⟩ o) ∧
      ∀ rs, sent rs ≤ min (amount f) cash →
        ((book.post a row).bind (fun mid => remit book id mid rs)).map
          (fun last => (last.remaining,last.retained,last.receivedBy f.payment.payer)) =
        .ok ((initial f).principal - (if b then min (amount f) cash else sent rs),
          (posted f).remaining.principal,sent rs) := by
  intro book row
  obtain ⟨on,pos⟩ := (positive_iff f).mp positive
  obtain ⟨a,result,passed,holder,share,kept,dis,_,ordinary,agents,receipts⟩ :=
    ThirdPartyTitle.split f on pos
  have former : s.seller ≠ a.holder := holder.symm ▸ Ne.symm f.payment.distinctFromCreditor
  have debtor : a.holder ≠ s.buyer := holder.symm ▸ f.payment.distinctFromDebtor
  let r : Receipt book a := ⟨id,time,cash,paid,passed,former,parties,debtor,ordinary⟩
  refine ⟨a,result,r,rfl,rfl,rfl,?_,?_⟩
  · exact former_payment_joint _ ⟨by simp [Surety.Moment.before],rfl,reports,b,read,nonempty,all⟩
  intro rs cap
  rw [← share] at cap
  have unused : a.atAgents.lookup id = none := by rw [agents]; rfl
  have e := forwarded_in_parts r rs cap holder unused reports b read nonempty all
  have total : a.remaining = (initial f).principal := by
    have bal := a.balanced
    rw [dis,Nat.add_zero] at bal
    exact bal
  have zero : a.receivedBy book.proposal.move.toParty = 0 := by
    rw [Account.receivedBy,receipts]; rfl
  rw [total,share,kept,zero,Nat.zero_add] at e
  exact e

theorem disputed (positive : 0 < amount f) (parties : s.buyer ≠ s.seller)
    (ns : List (Notice K P)) (ps : List (TransferProof K P))
    (id : K) (time : Surety.Moment) (cash : Nat) (paid : cash ≠ 0)
    (reports : List NoticeResult) (yes no : NoticeResult)
    (read : noticeResults ns (funding f).proposal time ps = .ok reports)
    (hy : yes ∈ reports) (hn : no ∈ reports)
    (accept : permitsOld yes = true) (refuse : permitsOld no = false) :
    let book := notified f ns ps
    let row : Entry K (Posting K P Unit) := ⟨(s.contract t.contract).id,id,time,
      .payAllocated ⟨s.buyer,s.seller,(),cash,false⟩ 0⟩
    ∃ a, (ledger f).atTime (effective f) = .ok a ∧
      book.post a row = .error .noticeEvidence := by
  intro book row
  obtain ⟨on,pos⟩ := (positive_iff f).mp positive
  obtain ⟨a,result,passed,holder,_,_,_,_,ordinary,_⟩ := ThirdPartyTitle.split f on pos
  have former : s.seller ≠ a.holder := holder.symm ▸ Ne.symm f.payment.distinctFromCreditor
  have debtor : a.holder ≠ s.buyer := holder.symm ▸ f.payment.distinctFromDebtor
  let r : Receipt book a := ⟨id,time,cash,paid,passed,former,parties,debtor,ordinary⟩
  exact ⟨a,result,disputed_payment r reports yes no read hy hn accept refuse⟩

open ThirdPartyCalendar in
theorem joint {Q R : Type} (h : ThirdPartyClaims.History t Q R) (d : Surety.Moment)
    (basis : h.payment.internalBasis = h.basis.internal)
    (offered : h.payment.file.handover.cash.day ≤ d.day)
    (positive : 0 < right h d) (parties : s.buyer ≠ s.seller)
    (ns : List (Notice K P)) (ps : List (TransferProof K P))
    (id : K) (time : Surety.Moment) (cash : Nat) (paid : cash ≠ 0)
    (reports : List NoticeResult) (b : Bool)
    (read : noticeResults ns (funding (atDay h d).history.toFile).proposal time ps = .ok reports)
    (nonempty : reports ≠ []) (all : ∀ n ∈ reports, permitsOld n = b) :
    let v := (atDay h d).history.toFile
    let book := notified v ns ps
    let row : Entry K (Posting K P Unit) := ⟨(s.contract t.contract).id,id,time,
      .payAllocated ⟨s.buyer,s.seller,(),cash,false⟩ 0⟩
    ∃ o a, Snapshot h d o ∧ (ledger v).atTime (effective v) = .ok a ∧
      ∃ r : Receipt book a, r.id = id ∧ r.time = time ∧ r.cash = cash ∧
      (∃ z, Composition.Witness (FormerCreditorPayment.model K P Unit)
        ⟨⟨book,a,r⟩,time,time,()⟩ z) ∧
      ∀ rs, sent rs ≤ min o.money.third.acquiredPrincipal cash →
        ((book.post a row).bind (fun mid => remit book id mid rs)).map
          (fun last => (last.remaining,last.retained,last.receivedBy h.payment.payer)) =
        .ok (due h - (if b then min o.money.third.acquiredPrincipal cash else sent rs),
          o.money.third.sellerPrincipal,sent rs) := by
  intro v book row
  have self : d.before d = false := by simp [Surety.Moment.before]
  obtain ⟨o,w⟩ := ThirdPartyClaims.jointly_realizable (atDay h d) ⟨⟨self,rfl,basis⟩,offered⟩
  have snap : Snapshot h d o := w
  obtain ⟨_,_,acq⟩ := amounts h d o snap
  obtain ⟨⟨l,_,amt,_,_⟩,_⟩ := (Family.witness_iff ..).mp w
  have seller : o.money.third.sellerPrincipal = (posted v).remaining.principal :=
    l.2.2.1.trans (congrArg PaymentComponents.Debt.principal l.2.1)
  have eq : o.money.third.acquiredPrincipal = amount v := amt
  obtain ⟨a,result,r,x,y,z,prior,post⟩ :=
    forwarded v (by omega) parties ns ps id time cash paid reports b read nonempty all
  refine ⟨o,a,snap,result,r,x,y,z,prior,?_⟩
  rw [seller,eq]
  exact post

end Obligations.Audit.ThirdPartyFormer
