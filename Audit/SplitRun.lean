import Audit.ChainSlices

namespace Obligations.Audit.SplitRun
open ClaimTransfer LedgerGrid SeriesOpening OpeningTrace OpeningRows GrantBound
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

def later (r : Row String P I) := !early c r

theorem replay (rs : List (Row String P I)) (s b : State c)
    (ok : PaidBefore.replay c rs s = .ok b) :
    b.stages = s.stages ∧ AccountFlow.Paid s.account b.account := by
  induction rs generalizing s with
  | nil => cases ok; exact ⟨rfl,AccountFlow.same _⟩
  | cons r rs ih =>
    rw [PaidBefore.replay] at ok
    obtain ⟨u,h,next⟩ := (FileFlow.bind_ok ..).mp ok
    have e := SeriesFlow.post c s u r h
    obtain ⟨eq,paid⟩ := ih _ next
    exact ⟨eq.trans e.1,AccountFlow.trans e.2 paid⟩

theorem split (t : Moment) (b : State c) (no : c.subsequent = [])
    (late : t.before c.base.proposal.move.effective = false) (ok : c.atTime t = .ok b) :
    ∃ rs a n, c.base.paymentRows t = .ok rs ∧
      PaidBefore.replay c (rs.filter (early c)) (start c) = .ok a ∧
      c.applyMove a (first c) = .ok n ∧
      PaidBefore.replay c (rs.filter (later c)) n = .ok b := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,m,h⟩ := (FileFlow.bind_ok ..).mp ok
  obtain ⟨rs,rows,run⟩ := (FileFlow.bind_ok ..).mp h
  have shape := SingleGrant.one c no t ps m
  rw [late,if_neg Bool.false_ne_true] at shape
  subst ps
  have sorted := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows
  obtain ⟨a,n,ys,read,_,step,after,eq,_⟩ := peel c [] rs (start c) b sorted run
  subst ys
  unfold resumeFrom at after
  obtain ⟨cur,pay,z⟩ := (FileFlow.bind_ok ..).mp after
  obtain ⟨_,moves,e⟩ := (FileFlow.bind_ok ..).mp z
  cases e
  obtain ⟨empty,_,last⟩ := PaidBefore.replayRows c _ [] n cur (fun _ _ => rfl) pay
  rw [empty] at moves
  have out : cur.snd = b := Except.ok.inj moves
  exact ⟨rs,a,n,rows,read,step,out ▸ last⟩

variable (price : Denominated P I)

theorem prior (t : Moment) (xs ys : List (Row String P I))
    (late : t.before (stamp price) = false)
    (short : (before price (stamp price)).base.paymentRows (stamp price) = .ok xs)
    (long : price.chain.base.paymentRows t = .ok ys) :
    ys.filter (early price.chain) = xs := by
  refine unique _ _ (filtered _ _ (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial
    PaymentPrefix.insert _ _ long)) (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial
    PaymentPrefix.insert _ _ short) ?_
  intro r
  rw [List.mem_filter,VisiblePayments.exact _ _ _ _ _ _ long,VisiblePayments.exact _ _ _ _ _ _ short]
  simp only [before,VisiblePayments.visible,List.mem_filter,early,stamp] at *
  constructor
  · rintro ⟨⟨m,eq,_,after⟩,lt⟩
    exact ⟨⟨m,lt⟩,eq,by simp [Moment.before] at lt ⊢; omega,after⟩
  rintro ⟨⟨m,lt⟩,eq,_,after⟩
  have le : t.before r.time = false := by simp [Moment.before] at late lt ⊢; omega
  exact ⟨⟨m,eq,le,after⟩,lt⟩

theorem opening (no : price.chain.subsequent = []) (b : State price.chain)
    (ok : (before price (stamp price)).atTime (stamp price) = .ok b) :
    ∃ xs a, (before price (stamp price)).base.paymentRows (stamp price) = .ok xs ∧
      PaidBefore.replay price.chain xs (start price.chain) = .ok a ∧
      price.chain.applyMove a (first price.chain) = .ok b := by
  let d := before price (stamp price)
  have ir : (stamp price).before d.base.proposal.move.effective = false := by simp [stamp,d,before,Moment.before]
  obtain ⟨rs,a,n,rows,paid,step,after⟩ := split d _ b no ir ok
  have all (r) (m : r ∈ rs) : early d r = true :=
    (List.mem_filter.mp ((VisiblePayments.exact _ _ _ _ _ _ rows r).mp m).1).2
  have eq : rs.filter (early d) = rs ∧ rs.filter (later d) = [] := by
    clear rows paid after
    induction rs with
    | nil => exact ⟨rfl,rfl⟩
    | cons r rs ih =>
      have h := ih (fun y m => all y (.tail _ m))
      simp [List.filter,later,all r (.head _),h.1,h.2]
  rw [eq.2] at after
  cases after
  rw [eq.1] at paid
  dsimp only [d] at paid
  rw [PaidBefore.replaySame] at paid
  exact ⟨rs,a,rows,paid,step⟩

theorem afterMove (no : price.chain.subsequent = []) (b : State price.chain)
    (openingRead : (before price (stamp price)).atTime (stamp price) = .ok b)
    (t : Moment) (s : State price.chain) (late : t.before (stamp price) = false)
    (ok : price.chain.atTime t = .ok s) :
    ∃ rs, price.chain.base.paymentRows t = .ok rs ∧
      PaidBefore.replay price.chain (rs.filter (later price.chain)) b = .ok s := by
  obtain ⟨xs,a,short,read,act⟩ := opening price no b openingRead
  obtain ⟨ys,u,n,long,paid,step,last⟩ := split price.chain _ s no late ok
  rw [prior price t xs ys late short long] at paid
  cases Except.ok.inj (read.symm.trans paid)
  cases Except.ok.inj (act.symm.trans step)
  exact ⟨ys,long,last⟩

end Obligations.Audit.SplitRun
