import Audit.TransferContinuation

namespace Obligations.Audit.TransferContinuation
open ClaimTransfer TransferPriority TransferRun TransferReplay TransferDelta
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (k : Case P) (cut stop seen : Moment) (p : Plan P) (r : Result P)

theorem conserved (ok : inspect k cut stop seen p = .ok r) :
    r.retained + r.acquired + r.performance + r.identity =
      k.contest.bundle.link.origin.principal ∧
    ∃ b, archive k cut seen = .ok b ∧ r.seller = b.title.recipient ∧
      r.retained + r.acquired ≤ b.last.due ∧ b.last.identity ≤ r.identity ∧
      b.last.discharged - b.last.identity ≤ r.performance := by
  obtain ⟨_,_,b,old,_,_,_,a,_,rfl⟩ := (exact ..).mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,s,_,_,_,⟨_,bal,id⟩,eq⟩ := (run_iff ..).mp old
  have total : b.last.due + b.last.discharged = k.contest.bundle.link.origin.principal := by
    rw [← eq]; exact bal
  have within : b.last.identity ≤ b.last.discharged := by rw [← eq]; exact id
  have limit := a.account.withinRemaining
  have paid : a.account.remaining + a.account.byPerformance + a.account.byIdentity =
      b.last.due := a.account.methodsAccounted
  refine ⟨?_,b,old,rfl,?_,?_,?_⟩ <;> simp only [report,Account.holderBalance] <;> omega

theorem periods (ok : inspect k cut stop seen p = .ok r) :
    ∃ b xs, archive k cut seen = .ok b ∧
      (chain k cut b p).base.paymentRows stop = .ok xs ∧ PaymentPrefix.sorted xs ∧
      (∀ v : Wire P, v ∈ b.lines.map Line.wire ++ xs ↔
        v ∈ k.contest.original ∧ v.right = k.contest.bundle.link.origin.target.duty ∧
        k.row.time.before v.time = true ∧ stop.before v.time = false) ∧
      (∀ x ∈ b.lines.map Line.wire, ∀ y ∈ xs, x.time.before y.time = true) := by
  obtain ⟨_,order,b,old,_,_,_,a,act,_⟩ := (exact ..).mp ok
  rw [LedgerGrid.eq_compute] at act
  unfold LedgerGrid.compute at act
  obtain ⟨_,_,mid⟩ := (FileFlow.bind_ok ..).mp act
  obtain ⟨xs,rows,_⟩ := (FileFlow.bind_ok ..).mp mid
  have h := (run_iff ..).mp old
  have early (v : Wire P) : v ∈ b.lines.map Line.wire ↔ v ∈ k.contest.original ∧
      v.right = k.contest.bundle.link.origin.target.duty ∧ k.row.time.before v.time = true ∧
      cut.before v.time = false := covered _ _ _ _ _ h v
  have late (v : Wire P) : v ∈ xs ↔ v ∈ k.contest.original ∧
      v.right = k.contest.bundle.link.origin.target.duty ∧ stop.before v.time = false ∧
      cut.before v.time = true := by
    unfold File.paymentRows at rows
    rw [VisiblePayments.exact _ _ _ _ _ _ rows v]
    simp [VisiblePayments.visible,chain]
  refine ⟨b,xs,old,rows,VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial
    PaymentPrefix.insert _ _ rows,?_,?_⟩
  · intro v
    have join (ys : List (Wire P)) : v ∈ ys ++ xs ↔ v ∈ ys ∨ v ∈ xs := by
      induction ys with
      | nil => simp
      | cons y ys ih => simp [ih,or_assoc]
    rw [join,early,late]
    have date : cut.before k.row.time = false := h.2.1
    constructor
    · rintro (⟨m,i,t,u⟩|⟨m,i,t,u⟩)
      · exact ⟨m,i,t,by simp [Moment.before] at order u ⊢; omega⟩
      exact ⟨m,i,by simp [Moment.before] at date u ⊢; omega,t⟩
    rintro ⟨m,i,t,u⟩
    cases cut.before v.time
    · exact Or.inl ⟨m,i,t,rfl⟩
    exact Or.inr ⟨m,i,u,rfl⟩
  intro x m y n
  have l := ((early x).mp m).2.2.2
  have u := ((late y).mp n).2.2.2
  simp [Moment.before] at l u ⊢
  omega

theorem later (u : Moment) (s : Result P)
    (after : stop.before p.proposal.move.effective = false) (le : u.before stop = false)
    (first : inspect k cut stop seen p = .ok r) (last : inspect k cut u seen p = .ok s) :
    r.seller = s.seller ∧ s.retained ≤ r.retained ∧ s.acquired ≤ r.acquired ∧
    r.identity ≤ s.identity ∧ r.performance ≤ s.performance ∧
    s.acquired + s.identity ≤ r.acquired + r.identity := by
  obtain ⟨_,_,b,old,_,_,_,a,x,rfl⟩ := (exact ..).mp first
  obtain ⟨_,_,d,prev,_,_,_,z,y,rfl⟩ := (exact ..).mp last
  have eq := Except.ok.inj (prev.symm.trans old)
  subst d
  obtain ⟨_,ret,move,id⟩ := ChainWindow.monotone (chain k cut b p) stop u a z after le x y
  unfold ChainFlow.total at move
  have bound (q : Account String P b.last.due) :
      q.holderBalance + q.retained + q.byPerformance + q.byIdentity = b.last.due := by
    have pay := q.methodsAccounted
    have cap := q.withinRemaining
    unfold Account.holderBalance
    omega
  have l := bound a.account
  have h := bound z.account
  simp only [report]
  exact ⟨trivial,ret,by omega,by omega,by omega,by omega⟩

open ClaimTransfer.Priority

theorem noHindsight (d : List (DebtorFinding String P)) (f : List (Knowledge String P))
    (late : ∀ a ∈ d, seen.before a.knownOn = true)
    (laterProof : ∀ a ∈ f, seen.before a.provedOn = true) :
    inspect (TransferArchive.add k d f) cut stop seen p = inspect k cut stop seen p := by
  have eq : disputed (TransferArchive.add k d f) cut stop seen = disputed k cut stop seen := by
    unfold disputed
    rw [TransferArchive.material_unchanged k seen d f late laterProof]
    rfl
  unfold inspect
  rw [eq,TransferRun.noHindsight k cut seen d f late laterProof]
  have rows : raw (TransferArchive.add k d f).contest stop = raw k.contest stop := rfl
  have good : clean (TransferArchive.add k d f).contest stop = clean k.contest stop := rfl
  have act (b : Book P) : (chain (TransferArchive.add k d f) cut b p).atTime stop = (chain k cut b p).atTime stop := rfl
  cases archive k cut seen <;> simp only [rows,good,act] <;> try rfl
  rename_i b
  cases raw k.contest stop <;> try rfl
  cases (chain k cut b p).atTime stop <;> rfl

theorem noIgnoredFinding (ok : inspect k cut stop seen p = .ok r)
    (v : Wire P) (m : v ∈ k.contest.original)
    (same : v.right = k.contest.bundle.link.origin.target.duty)
    (after : cut.before v.time = true) (limit : stop.before v.time = false)
    (f : DebtorFinding String P) (listed : f ∈ k.contest.evidence)
    (id : f.receipt = v.id) (right : f.right = v.right) : seen.before f.knownOn = true := by
  obtain ⟨_,_,_,_,⟨_,clear⟩,_⟩ := (exact ..).mp ok
  cases h : seen.before f.knownOn
  · have conflict : disputed k cut stop seen = true := by
      unfold disputed
      refine List.any_eq_true.mpr ⟨v,m,?_⟩
      simp [same,after,limit]
      refine ⟨f,?_,?_⟩
      · exact List.mem_filter.mpr ⟨listed,by simp [h]⟩
      · exact ⟨right.trans same,id⟩
    simp [clear] at conflict
  rfl

end Obligations.Audit.TransferContinuation
