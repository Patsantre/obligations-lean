import Audit.FundedSeries
import Audit.ReceiptCalendar

deriving instance DecidableEq for Obligations.ThirdPartyPayment.InternalBasis

namespace Obligations.Audit.FundedCalendar
open ClaimTransfer Bargain Consistency RecipientPayment PaymentAllocation ThirdPartyClaims ThirdPartyCalendar
open FundedSeries SeriesOpening NoticeDiagnosis NoticeCalendar NoticeScenarios NoticeCopies
open ReceiptCalendar (Demand request)
open Surety (Moment)
variable {D K P I Q R : Type} {s : Sales K P I} {t : Tender s}
variable [DecidableEq D] [DecidableEq K] [DecidableEq P]
variable (h : ThirdPartyClaims.History t Q R) (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)

def starts := decide (h.payment.internalBasis = h.basis.internal) &&
  decide (h.payment.file.handover.cash.day ≤ r.through.day) &&
  decide (s.buyer ≠ s.seller) && decide (0 < amount (receipt h r)) &&
  ds.all (fun d => SeriesOpening.check (book h r).series d.cut)

theorem starts_iff : starts h r ds = true ↔ Ready h r ∧
    ∀ d ∈ ds, Begins (book h r).series d.cut := by
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,checked,Ready,and_assoc]

def test : Option Bool :=
  if starts h r ds then ReceiptCalendar.verified (book h r) ev qs ds else none

def Later (A : Type) (o : ThirdPartyClaims.Outcome P I) (z : State h r)
    (xs : List (Notice K P)) (v : K → Nat) (d : Demand) :=
  let b := book h r
  let c := chain h r (current b xs d.cut)
  r.through.before d.cut = false ∧
  ∃ moves rows last out,
    c.movesThrough d.cut = .ok (first c :: moves) ∧ c.base.paymentRows d.cut = .ok rows ∧
    ready c rows = true ∧ resumeFrom c moves rows z = .ok last ∧
    last.account.remaining + last.account.discharged =
      o.money.third.acquiredPrincipal + o.money.third.sellerPrincipal ∧
    PairTurnover.Certified b.series.base last ev r.through A d.cut out ∧
    (request b ev v d).accepts last out = some true ∧
    TurnoverRange.attainable b.series.base last ev r.through d.amount

theorem later_iff (A : Type) (o : ThirdPartyClaims.Outcome P I) (z : State h r)
    (ok : Ready h r) (w : Snapshot h r.through o) (initial : Origin h r o z)
    (xs : List (Notice K P)) (v : K → Nat) (d : Demand) :
    Later h r ev A o z xs v d ↔ Begins (book h r).series d.cut ∧
      TurnoverCalendar.Meets (book h r) ev A xs (request (book h r) ev v d) := by
  let b := book h r
  let ns := current b xs d.cut
  let c := chain h r ns
  have firstStep := initial.2.2.2.2.2.2 ns
  have replayAt (moves rows) (m : c.movesThrough d.cut = .ok (first c :: moves))
      (p : c.base.paymentRows d.cut = .ok rows) (startTime : ready c rows = true) :
      TurnoverCalendar.ledger b xs d.cut = resumeFrom c moves rows z := by
    change c.atTime d.cut = _
    rw [LedgerGrid.eq_compute,LedgerGrid.compute,m,p]
    exact factor c moves rows startTime z firstStep
  constructor
  · rintro ⟨clock,moves,rows,last,out,m,p,time,run,_,cert,hit,_⟩
    exact ⟨(unchanged b.series ns _).mp ⟨moves,rows,m,p,time⟩,
      clock,last,out,(replayAt _ _ m p time).trans run,cert,hit⟩
  · rintro ⟨beginning,clock,last,out,run,cert,hit⟩
    obtain ⟨moves,rows,m,p,time⟩ := (unchanged b.series ns _).mpr beginning
    refine ⟨clock,moves,rows,last,out,m,p,time,(replayAt _ _ m p time).symm.trans run,
      ?_,cert,hit,ReceiptCalendar.balance b ev v d last out hit⟩
    exact last.account.balanced.trans (figures h r o ok w).2.2.symm

def Joint (A : Type) :=
  let b := book h r
  Ready h r ∧ Clean b ∧
  ∃ o z xs v, Snapshot h r.through o ∧
    ClaimTransferConsistency.model.admissible (shares h r) ∧
    Composition.Witness ClaimTransferConsistency.model (shares h r) (numbers h o) ∧
    Origin h r o z ∧ Completion r.through (letters r.copies) xs ∧
    (∀ q ∈ qs, Fits b xs (probe q)) ∧ ∀ d ∈ ds, Later h r ev A o z xs v d

theorem exact (A : Type) : test h r ev qs ds = some true ↔ Joint h r ev qs ds A := by
  let b := book h r
  constructor
  · intro yes
    unfold test at yes
    split at yes
    · rename_i pass
      obtain ⟨ok,all⟩ := (starts_iff ..).mp pass
      obtain ⟨clean,v,xs,complete,notices,checks⟩ := (ReceiptCalendar.verified_iff _ _ _ _ A).mp yes
      obtain ⟨o,w⟩ := snapshot h r ok
      obtain ⟨adm,agree⟩ := opening h r o ok w
      obtain ⟨z,init⟩ := origin h r o ok w
      refine ⟨ok,clean,o,z,xs,v,w,adm,agree,init,complete,notices,?_⟩
      intro d hd
      exact (later_iff h r ev A o z ok w init xs v d).mpr
        ⟨all d hd,checks _ (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩
    · contradiction
  · rintro ⟨ok,clean,o,z,xs,v,w,_,_,init,complete,notices,all⟩
    have checks := fun d hd => (later_iff h r ev A o z ok w init xs v d).mp (all d hd)
    have pass := (starts_iff h r ds).mpr ⟨ok,fun d hd => (checks d hd).1⟩
    rw [test,if_pos pass]
    refine (ReceiptCalendar.verified_iff b ev qs ds A).mpr
      ⟨clean,v,xs,complete,notices,?_⟩
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    exact (checks d hd).2

end Obligations.Audit.FundedCalendar
