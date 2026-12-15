import Audit.RejectedMove
import Audit.SingleReconciliation

namespace Obligations.Audit.UnassignedPeak
open ClaimTransfer PriceMaxima PriceObservations OpeningRows GrantBound PaymentWindow
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (xs : List PricePoint)

theorem readable (rs : List (Row P I)) (ok : price.paymentPoints none rs = .ok xs)
    (r : Row P I) (m : r ∈ rs) : ∃ a, price.chain.atTime r.time = .ok a := by
  induction rs generalizing xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [Denominated.paymentPoints] at ok
    obtain ⟨a,h,e⟩ := (FileFlow.bind_ok ..).mp ok
    obtain ⟨_,u,_⟩ := (FileFlow.bind_ok ..).mp e
    rcases List.mem_cons.mp m with rfl | rest
    · exact ⟨a,h⟩
    exact ih _ u rest

theorem atPayment (obs : price.observations cut none = .ok xs)
    (r : Row P I) (m : r ∈ price.chain.base.payments)
    (vis : VisiblePayments.visible price.chain.base.claim.id price.chain.base.opening cut
      price.chain.base.opensBeforeEntries r) :
    ∃ a, price.chain.atTime r.time = .ok a ∧ a.account.discharged ≤ peak cut .prior xs := by
  have copy := obs
  unfold Denominated.observations at copy
  obtain ⟨rs,rows,h⟩ := (FileFlow.bind_ok ..).mp copy
  obtain ⟨_,cash,_⟩ := (FileFlow.bind_ok ..).mp h
  obtain ⟨a,state⟩ := readable price _ rs cash r ((VisiblePayments.exact _ _ _ _ _ _ rows r).mpr ⟨m,vis⟩)
  let x : PricePoint := ⟨.prior,r.id,r.time,a.account.discharged⟩
  have mem : x ∈ xs := by
    apply (observations price cut none xs obs x).mpr
    exact .inl ⟨r,m,vis,by simp [atRow,state,Denominated.points,Option.filter,x]⟩
  exact ⟨a,state,(PriceBounds.upper cut .prior xs _).mp (Nat.le_refl _) x mem rfl vis.2.1⟩

theorem beforeLimit (obs : price.observations cut none = .ok xs)
    (late : cut.before (stamp price) = false) (b : LedgerGrid.State price.chain)
    (read : (before price (stamp price)).atTime (stamp price) = .ok b) :
    b.account.byPerformance ≤ peak cut .prior xs := by
  obtain ⟨rs,u,rows,run,val⟩ := pre price b read
  rw [val]
  by_cases empty : rs = []
  · subst rs; cases run; exact Nat.zero_le _
  obtain ⟨r,m,last⟩ := PriorPeak.latest rs
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows) empty
  obtain ⟨f,eq,_,after⟩ := (VisiblePayments.exact _ _ _ _ _ _ rows r).mp m
  have lt : r.time.before (stamp price) = true := (List.mem_filter.mp f).2
  have le : cut.before r.time = false := by simp [Moment.before] at late lt ⊢; omega
  obtain ⟨a,state,bound⟩ := atPayment price cut xs obs r (List.mem_filter.mp f).1 ⟨eq,le,after⟩
  have same := (PriorPeak.atLast price rs r rows lt last a state).1
  cases Except.ok.inj (run.symm.trans same)
  exact Nat.le_trans (Nat.sub_le _ _) bound

variable (a : LedgerGrid.State price.chain)

theorem window (obs : price.observations cut none = .ok xs)
    (keep : Row P I → Bool) (s : LedgerGrid.State price.chain)
    (base : s.account.discharged ≤ peak cut .prior xs)
    (last : trace price.chain keep cut s a)
    (each : ∀ r, active price.chain keep cut r → ∀ u, price.chain.atTime r.time = .ok u →
      trace price.chain keep r.time s u)
    (outside : ∀ r : Row P I, keep r = false → ∀ u, price.chain.atTime r.time = .ok u →
      u.account.discharged ≤ s.account.discharged) :
    peak cut .prior xs = a.account.discharged := by
  apply Nat.le_antisymm
  · rw [PriceBounds.upper]
    intro x m _ _
    rcases (observations price cut none xs obs x).mp m with ⟨r,input,vis,p⟩ | ⟨bad,_⟩
    · unfold atRow at p
      split at p
      · contradiction
      rename_i u state
      simp [Denominated.points,Option.filter] at p
      subst x
      cases h : keep r with
      | true =>
        have start := each r ⟨input,vis,h⟩ u state
        exact AccountFlow.discharged (ordered price.chain keep _ _ vis.2.1 s u a start last)
      | false =>
        obtain ⟨_,_,run⟩ := last
        exact Nat.le_trans (outside r h u state) (AccountFlow.discharged (SplitRun.replay price.chain _ s a run).2)
    contradiction
  have available (r) (v : active price.chain keep cut r) :
      ∃ u, price.chain.atTime r.time = .ok u ∧ trace price.chain keep r.time s u := by
    obtain ⟨u,h,_⟩ := atPayment price cut xs obs r v.1 v.2.1
    exact ⟨u,h,each r v u h⟩
  rcases finalRow price.chain keep cut s a last available with rfl | ⟨r,v,state⟩
  · exact base
  obtain ⟨u,h,bound⟩ := atPayment price cut xs obs r v.1 v.2.1
  cases Except.ok.inj (state.symm.trans h)
  exact bound

end Obligations.Audit.UnassignedPeak
