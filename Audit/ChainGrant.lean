import Audit.OpeningRows

namespace Obligations.Audit.ChainGrant
open ClaimTransfer LedgerGrid SeriesOpening GrantBound OpeningRows OpeningTrace
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

theorem earlier (c : Series String P I) (t : Moment) (s : State c)
    (lt : t.before c.base.proposal.move.effective = true) (ok : c.atTime t = .ok s) :
    s.stages = [] ∧ s.account.byIdentity = 0 ∧
      ∃ xs, c.base.paymentRows t = .ok xs ∧ PaidBefore.replay c xs (start c) = .ok s := by
  have inv := SeriesBound.atTime c t s ok
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,m,h⟩ := (FileFlow.bind_ok ..).mp ok
  have empty := MoveHead.shape c t ps m
  rw [if_pos lt] at empty
  subst ps
  obtain ⟨xs,rows,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨cur,step,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨_,last,e⟩ := (FileFlow.bind_ok ..).mp h
  cases e
  obtain ⟨eq,st,read⟩ := PaidBefore.replayRows c xs [] (start c) cur (fun _ _ => rfl) step
  rw [eq] at last
  have out : cur.snd = s := Except.ok.inj last
  subst s
  simp [start] at st
  simp [StageBound.Bound,StageBound.accepted,st] at inv
  exact ⟨st,inv,xs,rows,read⟩

variable (price : Denominated P I) (cut : Moment)

theorem firstRead (x : Stage String P) (xs)
    (ok : price.chain.transfersAt cut = .ok (x :: xs)) :
    x.proposal = price.chain.base.proposal ∧
    ∃ t b, t.before (stamp price) = false ∧ (before price t).atTime t = .ok b ∧
      FirstStage.kept (before price t) x b := by
  unfold Series.transfersAt at ok
  obtain ⟨b,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  have eq : StageBound.accepted b.stages = x :: xs := Except.ok.inj e
  unfold Series.lastMoveState at h
  obtain ⟨_,_,step⟩ := (FileFlow.bind_ok ..).mp h
  split at step
  · rename_i last _
    let t := last.proposal.move.effective
    let c := before price t
    have read : c.atTime t = .ok b := step
    cases le : t.before c.base.proposal.move.effective with
    | true =>
      have empty := (earlier c t b le read).1
      simp [StageBound.accepted,empty] at eq
    | false =>
      obtain ⟨_,_,y,_,_,kept,proposal,_,_⟩ := report c t b le read
      have same := FirstStage.accepted c y b kept x xs eq
      subst y
      exact ⟨proposal,t,b,le,read,kept⟩
  cases step
  contradiction

theorem nominal (g : GrantedPart) (ok : price.grant cut = .ok (some g)) :
    g.part.hi ≤ price.chain.base.claim.quantity := by
  obtain ⟨x,xs,s,h,time,read,lo,hi⟩ := origin price cut g ok
  obtain ⟨prop,t,b,late,actual,kept⟩ := firstRead price cut x xs h
  have date : g.time = stamp price := by rw [time,prop]; rfl
  rw [date] at read
  obtain ⟨rs,u,short,r1,val⟩ := pre price s read
  obtain ⟨ys,v,y,long,r2,keep,_,cap,_⟩ := report (before price t) t b late actual
  obtain ⟨_,a,_⟩ := kept
  obtain ⟨_,d,_⟩ := keep
  have first := (List.cons.inj (a.symm.trans d)).1
  subst y
  have eq := OpeningRows.same price t rs ys late short long
  change PaidBefore.replay (before price t) (ys.filter (early price.chain)) (start price.chain) = .ok v at r2
  rw [eq,PaidBefore.replaySame] at r2
  have same := Except.ok.inj (r1.symm.trans r2)
  subst v
  have bal : s.account.remaining + s.account.discharged = price.chain.base.claim.quantity := s.account.balanced
  have le : s.account.byPerformance ≤ s.account.discharged := Nat.sub_le _ _
  change x.quantity ≤ price.chain.base.claim.quantity - u.account.byPerformance at cap
  omega

theorem limit (t : Moment) (s b : State price.chain)
    (lt : t.before (stamp price) = true) (short : price.chain.atTime t = .ok s)
    (long : (before price (stamp price)).atTime (stamp price) = .ok b) :
    s.account.discharged ≤ b.account.byPerformance := by
  obtain ⟨_,zero,xs,hx,rx⟩ := earlier price.chain t s lt short
  obtain ⟨ys,v,hy,ry,val⟩ := pre price b long
  obtain ⟨tail,seg⟩ := PaymentPrefix.segment _ _ _ _ _ xs ys _ lt hx hy
  subst ys
  have bound := PaidBefore.monotone price.chain xs tail (start price.chain) s v rx ry
  rw [val]
  simpa [Account.byPerformance,zero] using bound

end Obligations.Audit.ChainGrant
