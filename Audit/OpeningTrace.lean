import Audit.FirstStage
import Audit.MoveHead
import Audit.SeriesOpening

namespace Obligations.Audit.OpeningTrace
open ClaimTransfer LedgerGrid SeriesOpening
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

theorem factor (ps : List (NextTransfer String P)) (rs : List (Row String P I))
    (s : State c) (ok : ready c rs = true) :
    resumeFrom c (first c :: ps) rs s =
      (c.applyMove s (first c) >>= resumeFrom c ps rs) := by
  cases h : c.applyMove s (first c) with
  | error why =>
    have step : move c (first c) s = .error why := by rw [move,h]; rfl
    cases rs with
    | nil => simp only [resumeFrom,List.forIn.loop,pure,Except.pure,bind,Except.bind,step]
    | cons r rs =>
      have span := spanStart (fun x : NextTransfer String P => !r.time.before x.proposal.move.effective) (first c) ps ok
      rw [resumeFrom,List.forIn.loop]
      simp only [process,span,List.forIn.loop,step,bind,Except.bind]
  | ok next =>
    have step : move c (first c) s = .ok (.yield next) := by rw [move,h]; rfl
    rw [FileFlow.ok_bind]
    cases rs with
    | nil => simp only [resumeFrom,List.forIn.loop,pure,Except.pure,bind,Except.bind,step]
    | cons r rs =>
      have eq : process c r ⟨first c :: ps,s⟩ = process c r ⟨ps,next⟩ := by
        have span := spanStart (fun x : NextTransfer String P => !r.time.before x.proposal.move.effective) (first c) ps ok
        unfold process
        simp only [span,List.forIn.loop,step,bind,Except.bind]
      simp only [resumeFrom,List.forIn.loop,eq]

def early (r : Row String P I) := r.time.before c.base.proposal.move.effective

private theorem complement (p : α → Bool) (rs : List α) (no : rs.filter p = []) :
    rs.filter (fun x => !p x) = rs := by
  induction rs with
  | nil => rfl
  | cons z zs ih =>
    cases d : p z <;> simp [List.filter,d] at no ⊢
    exact ih no

theorem peel (ps : List (NextTransfer String P)) (rs : List (Row String P I))
    (s b : State c) (sorted : PaymentPrefix.sorted rs)
    (ok : resumeFrom c (first c :: ps) rs s = .ok b) :
    ∃ a next tail, PaidBefore.replay c (rs.filter (early c)) s = .ok a ∧
      a.stages = s.stages ∧ c.applyMove a (first c) = .ok next ∧
      resumeFrom c ps tail next = .ok b ∧ tail = rs.filter (fun r => !early c r) ∧
      ((∀ r ∈ rs, early c r = true) → tail = []) := by
  induction rs generalizing s with
  | nil =>
    rw [factor c ps [] s rfl] at ok
    obtain ⟨next,h,e⟩ := (FileFlow.bind_ok ..).mp ok
    exact ⟨s,next,[],rfl,rfl,h,e,rfl,by simp⟩
  | cons r rs ih =>
    rw [PaymentPrefix.sorted] at sorted
    cases time : early c r with
    | false =>
      have no : rs.filter (early c) = [] := by
        cases e : rs.filter (early c) with
        | nil => rfl
        | cons y ys =>
          have m : y ∈ rs.filter (early c) := by rw [e]; exact .head _
          obtain ⟨mem,lt⟩ := List.mem_filter.mp m
          exact False.elim <| Bool.false_ne_true (time.symm.trans (PaymentPrefix.earlier _ _ _ (sorted.1 y mem) lt))
      have now : ready c (r :: rs) = true := by unfold early at time; simp [ready,time]
      rw [factor c ps _ s now] at ok
      obtain ⟨next,h,e⟩ := (FileFlow.bind_ok ..).mp ok
      have keep : rs.filter (fun x => !early c x) = rs := by
        exact complement _ _ no
      exact ⟨s,next,r :: rs,by simp [List.filter,time,no,PaidBefore.replay],rfl,h,e,
        by simp [List.filter,time,keep],fun all => False.elim (Bool.false_ne_true (time.symm.trans (all r (.head _))))⟩
    | true =>
      have span : (first c :: ps).span (fun x => !r.time.before x.proposal.move.effective) =
          ([],first c :: ps) := by
        unfold early at time
        simp [List.span,List.span.loop,first,time]
      unfold resumeFrom at ok
      rw [List.forIn.loop] at ok
      cases h : c.post s r with
      | error => simp [process,span,List.forIn.loop,bind,Except.bind,pure,Except.pure,h] at ok
      | ok a =>
        simp only [process,span,List.forIn.loop,bind,Except.bind,pure,Except.pure,h] at ok
        obtain ⟨u,n,tail,read,stages,step,rest,tailEq,last⟩ := ih a sorted.2 ok
        refine ⟨u,n,tail,?_,stages.trans (SeriesFlow.post c s a r h).1,step,rest,
          by simp [List.filter,time,tailEq],fun all => last (fun x m => all x (.tail _ m))⟩
        simp [List.filter,time,PaidBefore.replay,h,FileFlow.ok_bind,read]

theorem report (t : Moment) (b : State c)
    (late : t.before c.base.proposal.move.effective = false)
    (ok : c.atTime t = .ok b) :
    ∃ rs a x, c.base.paymentRows t = .ok rs ∧
      PaidBefore.replay c (rs.filter (early c)) (start c) = .ok a ∧
      FirstStage.kept c x b ∧ x.proposal = c.base.proposal ∧
      x.quantity ≤ c.base.claim.quantity - a.account.byPerformance ∧
      ((∀ r ∈ rs, early c r = true) → b.account.byPerformance = a.account.byPerformance) := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,h,run⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,rows,rest⟩ := (FileFlow.bind_ok ..).mp run
  have shape := MoveHead.shape c t ps h
  rw [late,if_neg Bool.false_ne_true] at shape
  obtain ⟨tail,rfl⟩ := shape
  have sorted := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows
  obtain ⟨a,n,ys,read,empty,step,after,_,last⟩ := peel c tail rs (start c) b sorted rest
  simp [start] at empty
  simp only [Series.applyMove,empty,List.isEmpty,if_true] at step
  obtain ⟨u,act,e⟩ := (FileFlow.bind_ok ..).mp step
  cases e
  let amount := if u.finding.passes then u.holderBalance + (u.byIdentity-a.account.byIdentity) else 0
  let x : Stage String P := ⟨c.base.proposal,u.finding,amount,u.byIdentity-a.account.byIdentity⟩
  let n : State c := {a with account := u,stages := [x]}
  have beginStage : FirstStage.kept c x n := ⟨[],rfl,by simp⟩
  have cash := PaidBefore.transfer c.base _ _ act
  change resumeFrom c tail ys n = .ok b at after
  unfold resumeFrom at after
  obtain ⟨cur,pay,z⟩ := (FileFlow.bind_ok ..).mp after
  obtain ⟨_,moves,eq⟩ := (FileFlow.bind_ok ..).mp z
  cases eq
  have valid := FirstStage.rows c x ys ⟨tail,n⟩ cur beginStage pay
  have finish := FirstStage.moves c x cur.fst cur.snd b valid moves
  refine ⟨rs,a,x,rows,read,finish.1,rfl,?_,?_⟩
  · rw [← cash]
    have bal := u.balanced
    have le := u.identityWithin
    dsimp only [x,amount,Account.byPerformance,Account.holderBalance]
    split <;> omega
  · intro all
    rw [last all] at pay
    cases pay
    exact finish.2.trans cash

end Obligations.Audit.OpeningTrace
