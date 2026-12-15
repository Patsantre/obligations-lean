import Audit.SeriesOpening
import Audit.ThirdPartyTitle

namespace Obligations.Audit.FundedSeries
open Consistency RecipientPayment PaymentAllocation ThirdPartyReceipt ThirdPartyClaims ThirdPartyCalendar
open ClaimTransfer SeriesOpening
open Surety (Moment)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq K] [DecidableEq P]

structure Register (D K P : Type) where
  through : Moment
  copies : List (NoticeCopies.Copy D K P)
  proofs : List (TransferProof K P) := []
  payments : List (Entry K (Posting K P Unit)) := []
  later : List (NextTransfer K P) := []
  immediate : List (K × K) := []
  evidence : Defences.Record K P := {}

variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)

def receipt := (atDay h r.through).history.toFile

def book : NoticeCalendar.Case D K P Unit :=
  let base := {ThirdPartyTitle.ledger (receipt h r) with
    completeThrough := r.through,
    notices := r.copies.map Prod.snd,proofs := r.proofs,payments := r.payments}
  ⟨r.copies,⟨base,r.later,r.immediate⟩,r.evidence,r.through⟩

def chain (ns : List (Notice K P)) := NoticeScenarios.replaceLetters (book h r).series ns

def Ready := h.payment.internalBasis = h.basis.internal ∧
  h.payment.file.handover.cash.day ≤ r.through.day ∧
  s.buyer ≠ s.seller ∧ 0 < amount (receipt h r)

theorem snapshot (ok : Ready h r) : ∃ o, Snapshot h r.through o := by
  have self : r.through.before r.through = false := by simp [Moment.before]
  exact ThirdPartyClaims.jointly_realizable _ ⟨⟨self,rfl,ok.1⟩,ok.2.1⟩

/-- Сверка размера долей по §§ 1–3. Основание перехода в выписке задаёт § 6. -/
def shares : Assessment (ClaimTransferConsistency.History K P Unit) Unit :=
  let f := receipt h r
  ⟨⟨(ThirdPartyTitle.ledger f).claim,f.eventId,f.payment.payer,effective f,principalPaid f,[]⟩,
    effective f,r.through,()⟩

def numbers (o : ThirdPartyClaims.Outcome P I) : ClaimTransferConsistency.Result P :=
  ⟨h.payment.payer,o.money.third.acquiredPrincipal,o.money.third.sellerPrincipal,0,0⟩

inductive Section where | one | two | three

def paragraph : Section → Paragraphs.Paragraph
  | .one => ⟨.succession,0⟩
  | .two => ⟨.succession,1⟩
  | .three => ⟨.succession,2⟩

theorem registered (i : Section) :
    Paragraphs.Specializes (ClaimTransferConsistency.model (K := K) (P := P) (I := Unit))
      (Paragraphs.entry (paragraph i)).statement := by
  cases i <;> repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

variable (o : ThirdPartyClaims.Outcome P I)

theorem figures (ok : Ready h r) (w : Snapshot h r.through o) :
    o.money.third.acquiredPrincipal = principalPaid (receipt h r) ∧
    o.money.third.sellerPrincipal = (posted (receipt h r)).remaining.principal ∧
    o.money.third.acquiredPrincipal + o.money.third.sellerPrincipal = (initial (receipt h r)).principal := by
  obtain ⟨_,balance,acq⟩ := amounts h r.through o w
  have paid : principalPaid (receipt h r) = taken h r.through := principal_exact _
  have on : h.basis = .independentUncompensatedInterest :=
    ((ThirdPartyTitle.positive_iff _).mp ok.2.2.2).1.1
  rw [right,on] at acq
  have parts := ((Family.witness_iff ..).mp w).1.1
  exact ⟨acq.trans paid.symm,parts.2.2.1.trans (congrArg PaymentComponents.Debt.principal parts.2.1),
    (Nat.add_comm ..).trans ((congrArg _ acq).trans balance)⟩

theorem opening (ok : Ready h r) (w : Snapshot h r.through o) :
    ClaimTransferConsistency.model.admissible (shares h r) ∧
    Composition.Witness ClaimTransferConsistency.model (shares h r) (numbers h o) := by
  obtain ⟨a,b,c⟩ := figures h r o ok w
  have pos := ((ThirdPartyTitle.positive_iff _).mp ok.2.2.2).2
  have cap : principalPaid (receipt h r) ≤ (initial (receipt h r)).principal := Nat.sub_le ..
  have valid : ClaimTransferConsistency.model.admissible (shares h r) :=
    ⟨⟨rfl,h.payment.distinctFromCreditor,h.payment.distinctFromDebtor,Ne.symm ok.2.2.1,
      Nat.lt_of_lt_of_le pos cap,pos⟩,by simp [shares,Moment.before]⟩
  refine ⟨valid,(ClaimTransferConsistency.opening_witness _ valid rfl _).mpr ?_⟩
  change numbers h o = ClaimTransferConsistency.Result.mk h.payment.payer
    (min (principalPaid (receipt h r)) (initial (receipt h r)).principal)
    ((initial (receipt h r)).principal - min (principalPaid (receipt h r)) (initial (receipt h r)).principal) 0 0
  have rest : o.money.third.sellerPrincipal = (initial (receipt h r)).principal - principalPaid (receipt h r) := by omega
  rw [Nat.min_eq_left cap,numbers,a,rest]

abbrev State := ChainState K P (initial (receipt h r)).principal

def Origin (z : State h r) :=
  z.account.holder = h.payment.payer ∧
  z.account.holderBalance = o.money.third.acquiredPrincipal ∧
  z.account.retained = o.money.third.sellerPrincipal ∧
  z.account.discharged = 0 ∧ z.account.otherUnapplied = 0 ∧
  z.stages = [⟨(funding (receipt h r)).proposal,.passed,o.money.third.acquiredPrincipal,0⟩] ∧
  ∀ ns, (chain h r ns).applyMove (start (chain h r ns)) (first (chain h r ns)) = .ok z

private theorem move_eq (ns : List (Notice K P)) :
    let f := receipt h r
    let b := (chain h r ns).base
    b.move (Account.opening b.claim) = (ThirdPartyTitle.ledger f).atTime (effective f) := by
  intro f _
  let l := ThirdPartyTitle.ledger f
  change l.move (Account.opening l.claim) = l.atTime (effective f)
  have no : l.paymentRows (effective f) = .ok [] := by
    simp [l,ThirdPartyTitle.ledger,File.paymentRows,rowsThrough,pure,Except.pure,bind,Except.bind]
  have time : (effective f).before l.opening = false := by simp [l,ThirdPartyTitle.ledger,Moment.before]
  have incl : l.includesMove l.proposal.move.effective = true := by
    simp [l,ThirdPartyTitle.ledger,File.includesMove,funding,Moment.before]
  have endTime : l.completeThrough.before (effective f) = false := time
  have dueTime : (effective f).before l.proposal.move.effective = false := time
  rw [File.atTime,no,time,incl,endTime]
  simp only [dueTime]
  change l.move (Account.opening l.claim) = (l.move (Account.opening l.claim) >>= fun a => pure a)
  cases l.move (Account.opening l.claim) <;> rfl

theorem origin (ok : Ready h r) (w : Snapshot h r.through o) : ∃ z, Origin h r o z := by
  let f := receipt h r
  obtain ⟨on,pos⟩ := (ThirdPartyTitle.positive_iff f).mp ok.2.2.2
  obtain ⟨a,run,passed,holder,share,kept,dis,extra,_⟩ := ThirdPartyTitle.split f on pos
  obtain ⟨acq,seller,_⟩ := figures h r o ok w
  have eq : a.holderBalance = o.money.third.acquiredPrincipal :=
    share.trans ((show amount f = principalPaid f by
      simp [amount,ThirdPartyConsistency.acquired,on.1,principalPaid]).trans acq.symm)
  have zero : a.byIdentity = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans a.identityWithin (Nat.le_of_eq dis))
  let z : State h r := {account := a,stages := [⟨(funding f).proposal,.passed,o.money.third.acquiredPrincipal,0⟩]}
  refine ⟨z,holder,eq,kept.trans seller.symm,dis,extra,rfl,?_⟩
  intro ns
  let c := chain h r ns
  have moved : c.base.move (Account.opening c.base.claim) = .ok a := (move_eq h r ns).trans run
  change c.applyMove (start c) (first c) = .ok z
  simp only [Series.applyMove,start,List.isEmpty,if_true,moved,bind,Except.bind,pure,Except.pure,
    passed,Finding.passes,zero,Nat.zero_sub,eq,Nat.add_zero]
  rfl

end Obligations.Audit.FundedSeries
