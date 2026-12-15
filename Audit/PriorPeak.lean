import Audit.ChainBalance

namespace Obligations.Audit.PriorPeak
open ClaimTransfer PriceMaxima PriceObservations GrantBound OpeningRows
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart)

theorem late (x : Stage String P) (tail) (ok : price.chain.transfersAt cut = .ok (x :: tail)) :
    cut.before (stamp price) = false := by
  unfold Series.transfersAt at ok
  obtain ⟨b,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  unfold Series.lastMoveState at h
  obtain ⟨ps,m,step⟩ := (FileFlow.bind_ok ..).mp h
  cases t : cut.before (stamp price) with
  | false => rfl
  | true =>
    have shape := MoveHead.shape price.chain cut ps m
    unfold stamp at t
    rw [if_pos t] at shape
    subst ps
    cases step
    simp [pure,Except.pure] at e

theorem readable (rs : List (Row P I)) (xs : List PricePoint)
    (ok : price.paymentPoints (some g) rs = .ok xs) (r : Row P I) (m : r ∈ rs) :
    ∃ a, price.chain.atTime r.time = .ok a := by
  induction rs generalizing xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [Denominated.paymentPoints] at ok
    obtain ⟨a,h,e⟩ := (FileFlow.bind_ok ..).mp ok
    obtain ⟨_,u,_⟩ := (FileFlow.bind_ok ..).mp e
    rcases List.mem_cons.mp m with rfl | rest
    · exact ⟨a,h⟩
    exact ih _ u rest

theorem latest (rs : List (Row P I)) (sorted : PaymentPrefix.sorted rs) (ne : rs ≠ []) :
    ∃ r ∈ rs, ∀ y ∈ rs, r.time.before y.time = false := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [PaymentPrefix.sorted] at sorted
    by_cases h : xs = []
    · subst xs; exact ⟨x,by simp,by simp [Moment.before]⟩
    obtain ⟨r,m,le⟩ := ih sorted.2 h
    refine ⟨r,.tail _ m,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · have lt := sorted.1 r m
      simp [Moment.before] at lt ⊢
      omega
    exact le y rest

theorem atLast (rs : List (Row P I)) (r : Row P I)
    (rows : (before price (stamp price)).base.paymentRows (stamp price) = .ok rs)
    (lt : r.time.before (stamp price) = true)
    (last : ∀ y ∈ rs, r.time.before y.time = false)
    (a : LedgerGrid.State price.chain) (read : price.chain.atTime r.time = .ok a) :
    PaidBefore.replay price.chain rs (SeriesOpening.start price.chain) = .ok a ∧
    a.account.byIdentity = 0 := by
  obtain ⟨_,zero,xs,hx,rx⟩ := ChainGrant.earlier price.chain _ a lt read
  have eq : rs = xs := by
    refine unique _ _ (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows)
      (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hx) ?_
    intro y
    constructor
    · intro m
      obtain ⟨f,eq,_,after⟩ := (VisiblePayments.exact _ _ _ _ _ _ rows y).mp m
      exact (VisiblePayments.exact _ _ _ _ _ _ hx y).mpr ⟨(List.mem_filter.mp f).1,eq,last y m,after⟩
    intro m
    obtain ⟨f,eq,le,after⟩ := (VisiblePayments.exact _ _ _ _ _ _ hx y).mp m
    have h := PaymentPrefix.between _ _ _ le lt
    have rev : (stamp price).before y.time = false := by simp [Moment.before] at h ⊢; omega
    exact (VisiblePayments.exact _ _ _ _ _ _ rows y).mpr ⟨List.mem_filter.mpr ⟨f,h⟩,eq,rev,after⟩
  subst xs
  exact ⟨rx,zero⟩

theorem exact (ok : price.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : price.observations cut (some g) = .ok xs) :
    peak cut .prior xs = g.part.lo := by
  apply Nat.le_antisymm (ChainBalance.prior price cut g ok xs obs)
  obtain ⟨first,tail,b,h,time,read,lo,_⟩ := origin price cut g ok
  have prop := (ChainGrant.firstRead price cut first tail h).1
  have date : g.time = stamp price := by rw [time,prop]; rfl
  rw [date] at read
  obtain ⟨rs,u,rows,run,val⟩ := pre price b read
  rw [lo,val]
  by_cases empty : rs = []
  · subst rs; cases run; exact Nat.zero_le _
  obtain ⟨r,m,last⟩ := latest rs
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows) empty
  obtain ⟨f,eq,_,after⟩ := (VisiblePayments.exact _ _ _ _ _ _ rows r).mp m
  have lt : r.time.before (stamp price) = true := (List.mem_filter.mp f).2
  have le : cut.before r.time = false := by
    have l := late price cut first tail h
    simp [Moment.before] at l lt ⊢
    omega
  have vis : VisiblePayments.visible price.chain.base.claim.id price.chain.base.opening cut
      price.chain.base.opensBeforeEntries r := ⟨eq,le,after⟩
  have input : r ∈ price.chain.base.payments := (List.mem_filter.mp f).1
  have copy := obs
  unfold Denominated.observations at copy
  obtain ⟨ys,hy,e⟩ := (FileFlow.bind_ok ..).mp copy
  obtain ⟨_,cash,_⟩ := (FileFlow.bind_ok ..).mp e
  obtain ⟨a,actual⟩ := readable price g ys _ cash r
    ((VisiblePayments.exact _ _ _ _ _ _ hy r).mpr ⟨input,vis⟩)
  obtain ⟨same,zero⟩ := atLast price rs r rows lt last a actual
  have ua := Except.ok.inj (run.symm.trans same)
  subst u
  let x : PricePoint := ⟨.prior,r.id,r.time,a.account.discharged⟩
  have member : x ∈ xs := by
    apply (observations price cut (some g) xs obs x).mpr
    refine .inl ⟨r,input,vis,?_⟩
    simp [atRow,actual,Denominated.points,Option.filter,date,lt,x]
  have bound := (PriceBounds.upper cut .prior xs _).mp (Nat.le_refl _) x member rfl le
  simpa [Account.byPerformance,zero,x] using bound

end Obligations.Audit.PriorPeak
