import Audit.GrantBound

namespace Obligations.Audit.SingleGrant
open ClaimTransfer StageBound LedgerGrid GrantBound
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

theorem one (no : c.subsequent = []) (t : Moment) (xs)
    (ok : c.movesThrough t = .ok xs) :
    xs = if t.before c.base.proposal.move.effective then [] else [⟨c.base.proposal,none⟩] := by
  by_cases a : (t.before c.base.opening || !c.base.includesMove c.base.proposal.move.effective) = true
  · simp only [Series.movesThrough,a,if_true] at ok; contradiction
  by_cases b : c.base.completeThrough.before t = true
  · simp only [Series.movesThrough,if_neg a,b,if_true] at ok; contradiction
  simp only [Series.movesThrough,if_neg a,if_neg b,no,ForIn.forIn,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure] at ok
  by_cases d : t.before c.base.proposal.move.effective = true
  · rw [if_pos d] at ok ⊢; cases ok; rfl
  rw [if_neg d] at ok ⊢
  exact (Except.ok.inj (show @Except.ok Issue _ [NextTransfer.mk c.base.proposal none] = Except.ok xs from ok)).symm

theorem early (p : NextTransfer String P) (rs : List (Row String P I)) (s : State c)
    (cur : Cursor c) (empty : s.stages = [])
    (time : ∀ r ∈ rs, r.time.before p.proposal.move.effective = true)
    (ok : List.forIn.loop (process c) rs ⟨[p],s⟩ = .ok cur) :
    cur.fst = [p] ∧ cur.snd.stages = [] := by
  induction rs generalizing s with
  | nil => cases ok; exact ⟨rfl,empty⟩
  | cons r rs ih =>
    have h := time r (.head _)
    have span : [p].span (fun x => !r.time.before x.proposal.move.effective) = ([],[p]) := by
      simp [List.span,List.span.loop,h]
    rw [List.forIn.loop] at ok
    cases e : c.post s r with
    | error => simp [process,span,List.forIn.loop,bind,Except.bind,pure,Except.pure,e] at ok
    | ok b =>
      simp only [process,span,List.forIn.loop,bind,Except.bind,pure,Except.pure,e] at ok
      exact ih b ((SeriesFlow.post c s b r e).1.trans empty) (fun x m => time x (.tail _ m)) ok

theorem atMove (p : NextTransfer String P) (s : State c)
    (head : c.movesThrough p.proposal.move.effective = .ok [p])
    (time : ∀ r ∈ c.base.payments, r.time.before p.proposal.move.effective = true)
    (ok : c.atTime p.proposal.move.effective = .ok s) :
    ∀ x ∈ accepted s.stages, x.proposal = p.proposal ∧ x.quantity ≤ s.account.remaining + s.account.byIdentity := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨_,m,h⟩ := (FileFlow.bind_ok ..).mp ok
  cases Except.ok.inj (m.symm.trans head)
  obtain ⟨rs,hrows,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨cur,step,h⟩ := (FileFlow.bind_ok ..).mp h
  have earlier := early c p rs {account := Account.opening c.base.claim} cur rfl
    (fun r mem => time r ((VisiblePayments.exact _ _ _ _ _ rs hrows r).mp mem).1) step
  obtain ⟨_,last,e⟩ := (FileFlow.bind_ok ..).mp h
  cases e
  rw [earlier.1] at last
  cases act : c.applyMove cur.snd p with
  | error => simp [List.forIn.loop,move,act,bind,Except.bind] at last
  | ok b =>
    simp [List.forIn.loop,move,act,bind,Except.bind,pure,Except.pure] at last
    subst b
    simp only [Series.applyMove,earlier.2,List.isEmpty,if_true] at act
    obtain ⟨a,_,eq⟩ := (FileFlow.bind_ok ..).mp act
    cases eq
    intro x mem
    have single := (List.mem_filter.mp mem).1
    simp at single
    subst x
    refine ⟨rfl,?_⟩
    dsimp only [Account.holderBalance]
    split <;> omega

theorem onDate (no : c.subsequent = []) (ok : c.movesThrough c.base.proposal.move.effective = .ok xs) :
    xs = [NextTransfer.mk c.base.proposal none] := by
  simpa [Moment.before] using one c no _ _ ok

variable (price : Denominated P I) (cut : Moment)

theorem firstRead (no : price.chain.subsequent = []) (x : Stage String P) (xs)
    (ok : price.chain.transfersAt cut = .ok (x :: xs)) :
    x.proposal = price.chain.base.proposal ∧ ∃ s, (before price x.proposal.move.effective).atTime x.proposal.move.effective = .ok s ∧
      x.quantity ≤ s.account.remaining + s.account.byIdentity := by
  let t := price.chain.base.proposal.move.effective
  let a := before price t
  unfold Series.transfersAt at ok
  obtain ⟨s,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  have eq : accepted s.stages = x :: xs := Except.ok.inj e
  unfold Series.lastMoveState at h
  obtain ⟨ps,m,step⟩ := (FileFlow.bind_ok ..).mp h
  have list := one price.chain no cut ps m
  cases d : cut.before price.chain.base.proposal.move.effective <;> simp only [d,Bool.false_eq_true,if_false,if_true] at list <;> rw [list] at step
  case true => cases step; contradiction
  have state : a.atTime t = .ok s := step
  have start : a.movesThrough t = .ok [NextTransfer.mk price.chain.base.proposal none] := by
    have read := state
    rw [eq_compute] at read
    unfold compute at read
    obtain ⟨moves,h,_⟩ := (FileFlow.bind_ok ..).mp read
    exact h.trans (congrArg Except.ok (onDate a no h))
  have earlier : ∀ r ∈ a.base.payments, r.time.before t = true :=
    fun _ m => (List.mem_filter.mp m).2
  have head := atMove a ⟨price.chain.base.proposal,none⟩ s start earlier state x
    (by rw [eq]; exact .head _)
  refine ⟨head.1,?_⟩
  rw [head.1]
  exact ⟨s,state,head.2⟩

theorem nominal (no : price.chain.subsequent = []) (g : GrantedPart)
    (ok : price.grant cut = .ok (some g)) : g.part.hi ≤ price.chain.base.claim.quantity := by
  obtain ⟨x,xs,s,h,time,read,lo,hi⟩ := origin price cut g ok
  obtain ⟨_,a,actual,limit⟩ := firstRead price cut no x xs h
  rw [time] at read
  have eq := Except.ok.inj (read.symm.trans actual)
  subst a
  have bal : s.account.remaining + s.account.discharged = price.chain.base.claim.quantity :=
    s.account.balanced
  have bound := s.account.identityWithin
  unfold Account.byPerformance at lo
  omega

end Obligations.Audit.SingleGrant
