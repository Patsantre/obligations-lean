import Audit.ChainCash
import Audit.SingleBook

namespace Obligations.Audit.ChainBook
open ClaimTransfer PriceMaxima PriceObservations OpeningRows GrantBound SnapshotBook LedgerGrid
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (xs : List PricePoint)
variable (a : State price.chain)

theorem noPassed (grant : price.grant cut = .ok none) (actual : price.chain.atTime cut = .ok a) :
    StageBound.accepted a.stages = [] := by
  cases late : cut.before (stamp price) with
  | true => rw [(ChainGrant.earlier price.chain cut a late actual).1]; rfl
  | false =>
    have h := RejectedMove.noneAccepted price cut grant
    unfold Series.transfersAt at h
    obtain ⟨s,short,e⟩ := (FileFlow.bind_ok ..).mp h
    have eq : StageBound.accepted s.stages = [] := Except.ok.inj e
    have stable := ChainIdentity.stable price cut s short
    have ne : s.stages ≠ [] := by
      unfold Series.lastMoveState at short
      obtain ⟨ps,m,u⟩ := (FileFlow.bind_ok ..).mp short
      split at u
      · rename_i last endAt
        let d := last.proposal.move.effective
        have le : d.before (stamp price) = false := by
          have shape := MoveHead.shape price.chain d ps (stable ps m last endAt)
          cases lt : d.before (stamp price) with
          | false => rfl
          | true =>
            unfold stamp at lt
            rw [if_pos lt] at shape
            rw [shape] at endAt
            contradiction
        exact ChainWindow.nonempty (before price d) d s le u
      rename_i empty
      have shape := MoveHead.shape price.chain cut ps m
      unfold stamp at late
      rw [late,if_neg Bool.false_ne_true] at shape
      obtain ⟨tail,rfl⟩ := shape
      simp [List.getLast?] at empty
    have same := (ChainIdentity.reconcile price cut s a short actual ne).1
    rw [same,eq]

theorem zero (grant : price.grant cut = .ok none) (actual : price.chain.atTime cut = .ok a) :
    a.account.byIdentity = 0 := by
  rcases RunInvariant.identity price.chain cut a actual with z | ⟨_,x,m,yes,_⟩
  · exact z
  have hit : x ∈ StageBound.accepted a.stages := List.mem_filter.mpr ⟨m,yes⟩
  rw [noPassed price cut a grant actual] at hit
  contradiction

theorem unassigned (ok : price.grant cut = .ok none)
    (obs : price.observations cut none = .ok xs) (actual : price.chain.atTime cut = .ok a) :
    peak cut .prior xs = a.account.discharged := by
  apply Nat.le_antisymm
  · rw [PriceBounds.upper]
    intro x m _ _
    rcases (observations price cut none xs obs x).mp m with ⟨r,_,vis,p⟩ | ⟨bad,_⟩
    · unfold atRow at p
      split at p
      · contradiction
      rename_i u state
      simp [Denominated.points,Option.filter] at p
      subst x
      exact ChainCash.monotone price.chain _ cut u a vis.2.1 state actual
    contradiction
  have full : a.account.discharged = a.account.byPerformance := by
    simp [Account.byPerformance,zero price cut a ok actual]
  rw [full]
  have copy := actual
  rw [eq_compute] at copy
  unfold compute at copy
  obtain ⟨ps,_,h⟩ := (FileFlow.bind_ok ..).mp copy
  obtain ⟨rs,rows,run⟩ := (FileFlow.bind_ok ..).mp h
  by_cases empty : rs = []
  · subst rs
    rw [ChainCash.onlyMoves price.chain ps (SeriesOpening.start price.chain) a run]
    exact Nat.zero_le _
  obtain ⟨r,m,last⟩ := PriorPeak.latest rs
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows) empty
  obtain ⟨mem,vis⟩ := (VisiblePayments.exact _ _ _ _ _ _ rows r).mp m
  obtain ⟨b,state,le⟩ := UnassignedPeak.atPayment price cut xs obs r mem vis
  obtain ⟨ts,tail,rest,later⟩ := ChainWindow.continueAt price.chain r.time cut b a vis.2.1 state actual
  have noneLeft : tail = [] := by
    cases e : tail with
    | nil => rfl
    | cons y ys =>
      obtain ⟨raw,v,lt⟩ := later y (by rw [e]; exact .head _)
      have n := (VisiblePayments.exact _ _ _ _ _ _ rows y).mpr ⟨raw,v⟩
      rw [last y n] at lt; contradiction
  rw [noneLeft] at rest
  rw [ChainCash.onlyMoves price.chain ts b a rest]
  exact Nat.le_trans (Nat.sub_le _ _) le

theorem whole (g : Option GrantedPart) (d : Discharge.Duty String P)
    (ok : price.snapshot cut = .ok (g,d)) (actual : price.chain.atTime cut = .ok a)
    (n : Nat) (read : (book d).remaining d.target cut cut = .ok n) :
    n = a.account.remaining := by
  cases g with
  | some g => exact ChainReconciliation.whole price cut g a d ok actual n read
  | none =>
    obtain ⟨points,obs,sum⟩ := balance price cut none d ok n read
    have grant := (price.snapshot_trace cut _ d ok).1
    change n + peak cut .prior points = _ at sum
    rw [unassigned price cut points a grant obs actual] at sum
    exact Nat.add_right_cancel (sum.trans a.account.balanced.symm)

end Obligations.Audit.ChainBook
