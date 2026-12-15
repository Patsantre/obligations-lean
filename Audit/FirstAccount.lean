import Audit.PaymentWindow

namespace Obligations.Audit.FirstAccount
open ClaimTransfer LedgerGrid SeriesOpening GrantBound OpeningRows
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart)

structure Initial (b : State price.chain) : Prop where
  read : (before price (stamp price)).atTime (stamp price) = .ok b
  date : g.time = stamp price
  late : cut.before g.time = false
  share : g.part.hi - g.part.lo = b.account.holderBalance + b.account.byIdentity
  seller : price.chain.base.claim.quantity - g.part.hi = b.account.retained
  single : ∃ x, price.chain.transfersAt cut = .ok [x] ∧
    x.byIdentity = b.account.byIdentity ∧ x.proposal.move.effective = g.time

theorem stages (no : price.chain.subsequent = []) (x : Stage String P) (tail)
    (ok : price.chain.transfersAt cut = .ok (x :: tail)) (b : State price.chain)
    (read : (before price (stamp price)).atTime (stamp price) = .ok b) :
    StageBound.accepted b.stages = x :: tail := by
  unfold Series.transfersAt at ok
  obtain ⟨s,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  unfold Series.lastMoveState at h
  obtain ⟨ps,m,step⟩ := (FileFlow.bind_ok ..).mp h
  have shape := SingleGrant.one price.chain no cut ps m
  rw [shape] at step
  cases lt : cut.before price.chain.base.proposal.move.effective <;>
    simp only [lt,if_true,Bool.false_eq_true,if_false] at step
  case true => cases step; simp [pure,Except.pure] at e
  have actual : (before price (stamp price)).atTime (stamp price) = .ok s := step
  cases Except.ok.inj (read.symm.trans actual)
  exact Except.ok.inj e

theorem describe (no : price.chain.subsequent = []) (ok : price.grant cut = .ok (some g)) :
    ∃ b, Initial price cut g b := by
  obtain ⟨x,tail,b,h,time,read,lo,hi⟩ := origin price cut g ok
  have date : g.time = stamp price := by rw [time,(ChainGrant.firstRead price cut x tail h).1]; rfl
  rw [date] at read
  have late := PriorPeak.late price cut x tail h
  have eq := stages price cut no x tail h b read
  obtain ⟨rows,a,_,prior,step⟩ := SplitRun.opening price no b read
  obtain ⟨empty,paid⟩ := SplitRun.replay price.chain _ _ _ prior
  have zero : a.account.byIdentity = 0 := paid.2.2
  change a.stages = [] at empty
  have bal : b.account.remaining + b.account.discharged = price.chain.base.claim.quantity :=
    b.account.balanced
  have limit := b.account.withinRemaining
  have ident := b.account.identityWithin
  have stage : tail = [] ∧ x.quantity = b.account.holderBalance + b.account.byIdentity ∧
      x.byIdentity = b.account.byIdentity := by
    simp only [Series.applyMove,empty,List.isEmpty,if_true] at step
    obtain ⟨u,_,e⟩ := (FileFlow.bind_ok ..).mp step
    cases e
    cases t : u.finding.passes <;> simp [StageBound.accepted,t,zero] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp [t]
  refine ⟨b,read,date,by rw [date]; exact late,by omega,?_,?_⟩
  · have size := stage.2.1
    unfold Account.holderBalance at size
    unfold Account.byPerformance at lo
    omega
  · rw [stage.1] at h
    exact ⟨x,h,stage.2.2,time.symm⟩

end Obligations.Audit.FirstAccount
