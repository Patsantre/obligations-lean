import Audit.SingleGrant
import Audit.PaymentPrefix

namespace Obligations.Audit.PaidBefore
open ClaimTransfer AccountFlow LedgerGrid SingleGrant GrantBound
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

theorem acquisition {n : Nat} (a b : Account String P n) (debtor : P) (rule : IdentityRule)
    (ok : a.afterAcquisition debtor rule = .ok b) :
    b.byPerformance = a.byPerformance := by
  simp only [Account.afterAcquisition,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  cases rule <;> first | contradiction | cases ok <;> simp [Account.byPerformance] <;> omega

private theorem branch {α : Type} {p : Prop} [Decidable p] {x y z : α} (e : (if p then x else y) = z) :
    x = z ∨ y = z := by split at e <;> simp [e]

theorem transfer (f : File String P I) (a b : Account String P f.claim.quantity)
    (ok : f.move a = .ok b) : b.byPerformance = a.byPerformance := by
  simp only [File.move,pure,Except.pure,FileFlow.ok_bind] at ok
  obtain ⟨_,_,h⟩ := (FileFlow.bind_ok ..).mp ok
  rcases branch h with bad | h
  · cases bad; rfl
  obtain ⟨_,_,e⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨_,_,u⟩ := (FileFlow.bind_ok ..).mp e
  rcases branch u with bad | u
  · cases bad; rfl
  have final := acquisition _ _ _ _ u
  exact final

variable (c : Series String P I)

def replay : List (Row String P I) → State c → Except Issue (State c)
  | [], s => .ok s
  | r :: rs, s => c.post s r >>= replay rs

theorem monotone (xs tail : List (Row String P I)) (s a b : State c)
    (short : replay c xs s = .ok a) (long : replay c (xs ++ tail) s = .ok b) :
    a.account.byPerformance ≤ b.account.byPerformance := by
  induction xs generalizing s with
  | nil =>
    cases short
    induction tail generalizing a with
    | nil => cases long; exact Nat.le_refl _
    | cons r rs ih =>
      change replay c (r :: rs) a = .ok b at long
      rw [replay] at long
      obtain ⟨u,h,e⟩ := (FileFlow.bind_ok ..).mp long
      have pay := (SeriesFlow.post c a u r h).2
      have le := discharged pay
      have eq := pay.2.2
      apply Nat.le_trans _ (ih u e)
      unfold Account.byPerformance
      omega
  | cons r rs ih =>
    rw [replay] at short
    simp only [List.cons_append,replay] at long
    obtain ⟨a1,p,h⟩ := (FileFlow.bind_ok ..).mp short
    obtain ⟨a2,q,e⟩ := (FileFlow.bind_ok ..).mp long
    cases Except.ok.inj (p.symm.trans q)
    exact ih _ h e

theorem replayRows (rs : List (Row String P I)) (ps : List (NextTransfer String P))
    (s : State c) (cur : Cursor c)
    (earlier : ∀ r ∈ rs, ps.span (fun x => !r.time.before x.proposal.move.effective) = ([],ps))
    (ok : List.forIn.loop (process c) rs ⟨ps,s⟩ = .ok cur) :
    cur.fst = ps ∧ cur.snd.stages = s.stages ∧ replay c rs s = .ok cur.snd := by
  induction rs generalizing s with
  | nil => cases ok; exact ⟨rfl,rfl,rfl⟩
  | cons r rs ih =>
    have span := earlier r (.head _)
    rw [List.forIn.loop] at ok
    cases e : c.post s r with
    | error => simp [process,span,List.forIn.loop,bind,Except.bind,pure,Except.pure,e] at ok
    | ok b =>
      simp only [process,span,List.forIn.loop,bind,Except.bind,pure,Except.pure,e] at ok
      obtain ⟨a,h,u⟩ := ih _ (fun x m => earlier x (.tail _ m)) ok
      exact ⟨a,h.trans (SeriesFlow.post c s b r e).1,by rw [replay,e]; exact u⟩

def start : State c := {account := Account.opening c.base.claim}

theorem run (no : c.subsequent = []) (t : Moment) (b : State c)
    (early : ∀ r ∈ c.base.payments, t.before r.time = false →
      r.time.before c.base.proposal.move.effective = true)
    (ok : c.atTime t = .ok b) :
    ∃ rs s, c.base.paymentRows t = .ok rs ∧ replay c rs (start c) = .ok s ∧
      s.account.byIdentity = 0 ∧ b.account.byPerformance = s.account.byPerformance ∧
      (t.before c.base.proposal.move.effective = true → b = s) := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,m,h⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,hrows,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨cur,step,h⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨_,last,e⟩ := (FileFlow.bind_ok ..).mp h
  cases e
  have shape := one c no t ps m
  have skipMoves (r : Row String P I) (mem : r ∈ rs) :
      ps.span (fun x => !r.time.before x.proposal.move.effective) = ([],ps) := by
    obtain ⟨a,_,le,_⟩ := (VisiblePayments.exact _ _ _ _ _ _ hrows r).mp mem
    have lt := early r a le
    rw [shape]
    split <;> simp [List.span,List.span.loop,lt]
  obtain ⟨moves,empty,paid⟩ := replayRows c rs ps (start c) cur skipMoves step
  have inv := SeriesBound.rows c rs ⟨ps,start c⟩ cur (by simp [start,StageBound.Bound,StageBound.accepted,Account.opening]) step
  have zero : cur.snd.account.byIdentity = 0 := by
    simp [start] at empty
    simpa [StageBound.Bound,StageBound.accepted,empty] using inv
  refine ⟨rs,cur.snd,hrows,paid,zero,?_⟩
  rw [moves,shape] at last
  split at last
  · cases last; simp
  rename_i late
  simp [List.forIn.loop,move,bind,Except.bind,pure,Except.pure] at last
  cases act : c.applyMove cur.snd ⟨c.base.proposal,none⟩ with
  | error => simp [act] at last
  | ok a =>
    simp [act] at last
    subst a
    simp [start] at empty
    simp only [Series.applyMove,empty,List.isEmpty,if_true] at act
    obtain ⟨_,cash,eq⟩ := (FileFlow.bind_ok ..).mp act
    cases eq
    exact ⟨transfer c.base _ _ cash,fun h => False.elim (late h)⟩

variable (price : Denominated P I)

theorem replaySame (stamp : Moment) (xs : List (Row String P I)) (s : State price.chain) :
    replay (before price stamp) xs s = replay price.chain xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    have eq : replay (before price stamp) rs = replay price.chain rs := funext ih
    rw [replay,replay,eq]
    rfl

theorem limit (no : price.chain.subsequent = []) (t stamp : Moment) (s b : State price.chain)
    (time : stamp = price.chain.base.proposal.move.effective)
    (lt : t.before stamp = true)
    (short : price.chain.atTime t = .ok s)
    (long : (before price stamp).atTime stamp = .ok b) :
    s.account.discharged ≤ b.account.byPerformance := by
  subst stamp
  let a := before price price.chain.base.proposal.move.effective
  obtain ⟨xs,u,hx,rx,zero,_,eq⟩ := run price.chain no t s
    (fun r _ le => PaymentPrefix.between _ _ _ le lt) short
  obtain ⟨ys,v,hy,ry,_,val,_⟩ := run a no _ b (fun r m _ => (List.mem_filter.mp m).2) long
  obtain ⟨tail,seg⟩ := PaymentPrefix.segment _ _ _ _ _ xs ys _ lt hx hy
  subst ys
  dsimp only [a] at ry
  rw [replaySame] at ry
  have bound := monotone price.chain xs tail (start price.chain) u v rx ry
  rw [eq lt,val]
  simpa [Account.byPerformance,zero] using bound

end Obligations.Audit.PaidBefore
