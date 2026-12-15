import Audit.ChainStart

namespace Obligations.Audit.ChainPeaks
open ClaimTransfer PriceObservations PriceMaxima PriceBounds SinglePeaks OpeningTrace
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart) (xs : List PricePoint)
variable (b : LedgerGrid.State price.chain)

theorem upperBounds (grant : price.grant cut = .ok (some g))
    (obs : price.observations cut (some g) = .ok xs) (actual : price.chain.atTime cut = .ok b) :
    peak cut .acquired xs ≤ held price g b ∧ peak cut .retained xs ≤ kept price g b := by
  have date := (ChainStart.limits price cut g b grant actual).1
  have check (x : PricePoint) (m : x ∈ xs) :
      (x.leg = .acquired → x.amount ≤ held price g b) ∧
      (x.leg = .retained → x.amount ≤ kept price g b) := by
    rcases (observations price cut (some g) xs obs x).mp m with ⟨r,_,vis,p⟩ | ⟨_,m⟩
    · unfold atRow at p
      split at p
      · contradiction
      rename_i a state
      unfold Denominated.points at p
      cases lt : r.time.before g.time <;> simp [Option.filter,lt] at p
      · rw [date] at lt
        obtain ⟨_,seller,total,_⟩ := ChainWindow.monotone price.chain _ _ a b lt vis.2.1 state actual
        unfold ChainFlow.total at total
        rcases p with rfl | rfl <;> simp [held,kept] <;> omega
      subst x; simp
    cases t : price.chain.transfersAt cut <;> rw [t] at m
    · contradiction
    obtain ⟨_,_,rfl⟩ := m
    simp [Stage.identityPoint]
  rw [upper,upper]
  exact ⟨fun x m e _ => (check x m).1 e,fun x m e _ => (check x m).2 e⟩

theorem lowerBounds (grant : price.grant cut = .ok (some g))
    (obs : price.observations cut (some g) = .ok xs) (actual : price.chain.atTime cut = .ok b) :
    held price g b ≤ peak cut .acquired xs ∧ kept price g b ≤ peak cut .retained xs := by
  obtain ⟨date,_,_,no⟩ := ChainStart.limits price cut g b grant actual
  have copy := obs
  unfold Denominated.observations at copy
  obtain ⟨rs,rows,h⟩ := (FileFlow.bind_ok ..).mp copy
  obtain ⟨_,cash,_⟩ := (FileFlow.bind_ok ..).mp h
  by_cases all : ∀ r ∈ rs, early price.chain r = true
  · obtain ⟨share,seller⟩ := no rs rows all
    unfold ChainFlow.total at share
    unfold held kept
    exact ⟨by omega,by omega⟩
  have ne : rs ≠ [] := by intro nil; simp [nil] at all
  have sorted := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows
  obtain ⟨r,m,last⟩ := PriorPeak.latest rs sorted ne
  have late : r.time.before g.time = false := by
    cases e : r.time.before g.time with
    | false => rfl
    | true =>
      apply False.elim
      apply all
      intro y n
      have le := last y n
      rw [date] at e
      simp [early,OpeningRows.stamp,Moment.before] at le e ⊢
      omega
  have le := (VisiblePayments.exact _ _ _ _ _ _ rows r).mp m
  obtain ⟨a,state⟩ := PriorPeak.readable price g rs _ cash r m
  have after := late
  rw [date] at after
  obtain ⟨ps,tail,run,rest⟩ := ChainWindow.continueAt price.chain r.time cut a b le.2.2.1 state actual
  have empty : tail = [] := by
    cases e : tail with
    | nil => rfl
    | cons y ys =>
      obtain ⟨mem,vis,lt⟩ := rest y (by rw [e]; exact .head _)
      have n := (VisiblePayments.exact _ _ _ _ _ _ rows y).mpr ⟨mem,vis⟩
      rw [last y n] at lt; contradiction
  rw [empty] at run
  obtain ⟨seller,total⟩ := ChainStart.noRows price.chain ps a b (ChainWindow.nonempty _ _ _ after state) run
  unfold ChainFlow.total at total
  have one (x : PricePoint) (n : x ∈ price.points (some g) r.id r.time a.account)
      (time : x.time = r.time) : x.amount ≤ peak cut x.leg xs := by
    have mem : x ∈ xs := (observations price cut _ xs obs x).mpr
      (.inl ⟨r,le.1,le.2,by simp [atRow,state,n]⟩)
    exact (upper cut x.leg xs _).mp (Nat.le_refl _) x mem rfl (by rw [time]; exact le.2.2.1)
  have bound : held price g a ≤ peak cut .acquired xs :=
    one ⟨.acquired,r.id,r.time,held price g a⟩ (by simp [Denominated.points,Option.filter,late,held]) rfl
  have own : kept price g a ≤ peak cut .retained xs :=
    one ⟨.retained,r.id,r.time,kept price g a⟩ (by simp [Denominated.points,Option.filter,late,kept]) rfl
  unfold held kept at *
  exact ⟨by omega,by omega⟩

end Obligations.Audit.ChainPeaks
