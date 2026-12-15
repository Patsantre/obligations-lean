import Audit.ChainWindow

namespace Obligations.Audit.ChainStart
open ClaimTransfer SeriesOpening LedgerGrid GrantBound OpeningRows OpeningTrace ChainFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

theorem noRows (ps : List (NextTransfer String P)) (s b : State c) (h : s.stages ≠ [])
    (ok : resumeFrom c ps [] s = .ok b) :
    b.account.retained = s.account.retained ∧ total c b = total c s := by
  induction ps generalizing s with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [Timeline.factor c p ps [] s (by simp)] at ok
    obtain ⟨a,step,run⟩ := (FileFlow.bind_ok ..).mp ok
    obtain ⟨ne,r,t,_⟩ := ChainFlow.next c s a p h step
    obtain ⟨e,f⟩ := ih a ne run
    exact ⟨e.trans r,f.trans t⟩

variable (price : Denominated P I) (cut : Moment) (g : GrantedPart) (b : State price.chain)

theorem accepted (x : Stage String P) (tail) (h : price.chain.transfersAt cut = .ok (x :: tail))
    (ok : price.chain.atTime cut = .ok b) : StageBound.accepted b.stages = x :: tail := by
  unfold Series.transfersAt at h
  obtain ⟨s,short,e⟩ := (FileFlow.bind_ok ..).mp h
  have eq : StageBound.accepted s.stages = x :: tail := Except.ok.inj e
  have ne : s.stages ≠ [] := by intro nil; simp [StageBound.accepted,nil] at eq
  rw [(ChainIdentity.reconcile price cut s b short ok ne).1,eq]

theorem later (ps : List (NextTransfer String P)) (rs : List (Row String P I))
    (x : Stage String P) (n : State c) (a : State c)
    (startStage : n.stages = [x]) (run : resumeFrom c ps rs n = .ok a)
    : FirstStage.kept c x a := by
  unfold resumeFrom at run
  obtain ⟨cur,pay,z⟩ := (FileFlow.bind_ok ..).mp run
  obtain ⟨_,moves,e⟩ := (FileFlow.bind_ok ..).mp z
  cases e
  have beginStage : FirstStage.kept c x n := ⟨[],startStage,by simp⟩
  have valid := FirstStage.rows c x rs ⟨ps,n⟩ cur beginStage pay
  exact (FirstStage.moves c x cur.fst cur.snd a valid moves).1

theorem limits (grant : price.grant cut = .ok (some g)) (ok : price.chain.atTime cut = .ok b) :
    g.time = stamp price ∧ total price.chain b ≤ g.part.hi - g.part.lo ∧
    b.account.retained ≤ price.chain.base.claim.quantity - g.part.hi ∧
    (∀ rs, price.chain.base.paymentRows cut = .ok rs → (∀ r ∈ rs, early price.chain r = true) →
      total price.chain b = g.part.hi - g.part.lo ∧
      b.account.retained = price.chain.base.claim.quantity - g.part.hi) := by
  obtain ⟨x,tail,s,h,time,read,lo,hi⟩ := origin price cut g grant
  have late := PriorPeak.late price cut x tail h
  have date : g.time = stamp price := by rw [time,(ChainGrant.firstRead price cut x tail h).1]; rfl
  rw [date] at read
  obtain ⟨xs,v,hx,rx,val⟩ := pre price s read
  have eq := accepted price cut b x tail h ok
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,m,u⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,rows,run⟩ := (FileFlow.bind_ok ..).mp u
  have shape := MoveHead.shape price.chain cut ps m
  unfold stamp at late
  rw [late,if_neg Bool.false_ne_true] at shape
  obtain ⟨ts,rfl⟩ := shape
  have sorted := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows
  obtain ⟨a,n,ys,prior,empty,step,after,_,last⟩ := peel price.chain ts rs (start price.chain) b sorted run
  rw [SplitRun.prior price cut xs rs late hx rows] at prior
  cases Except.ok.inj (rx.symm.trans prior)
  have zero : v.account.byIdentity = 0 := (SplitRun.replay price.chain _ _ _ rx).2.2.2
  simp [start] at empty
  simp only [Series.applyMove,empty,List.isEmpty,if_true] at step
  obtain ⟨w,act,e⟩ := (FileFlow.bind_ok ..).mp step
  cases e
  let amount := if w.finding.passes then w.holderBalance + (w.byIdentity-v.account.byIdentity) else 0
  let y : Stage String P := ⟨price.chain.base.proposal,w.finding,amount,w.byIdentity-v.account.byIdentity⟩
  let n : State price.chain := {v with account := w,stages := [y]}
  change resumeFrom price.chain ts ys n = .ok b at after
  have first := later price.chain ts ys y n b rfl after
  have same := FirstStage.accepted price.chain y b first x tail eq
  have pass : x.finding.passes = true := by
    have mem : x ∈ StageBound.accepted b.stages := by rw [eq]; exact .head _
    exact (List.mem_filter.mp mem).2
  rw [same] at pass hi
  change w.finding.passes = true at pass
  have share : total price.chain n = g.part.hi - g.part.lo := by
    simp [total,n,hi,y,amount,zero,pass]; omega
  have seller : n.account.retained = price.chain.base.claim.quantity - g.part.hi := by
    have cash := PaidBefore.transfer price.chain.base _ _ act
    have bal : w.remaining + w.discharged = price.chain.base.claim.quantity := w.balanced
    have within := w.withinRemaining
    have id := w.identityWithin
    simp only [total,n,Account.holderBalance] at share ⊢
    unfold Account.byPerformance at cash val lo
    omega
  have progress := ChainFlow.resume price.chain ts ys n b (by simp [n]) after
  refine ⟨date,Nat.le_trans progress.2.2.1 (Nat.le_of_eq share),Nat.le_trans progress.2.1 (Nat.le_of_eq seller),?_⟩
  intro us row all
  cases Except.ok.inj (rows.symm.trans row)
  rw [last all] at after
  obtain ⟨r,t⟩ := noRows price.chain ts n b (by simp [n]) after
  exact ⟨t.trans share,r.trans seller⟩

end Obligations.Audit.ChainStart
