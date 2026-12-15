import Audit.UnassignedPeak

namespace Obligations.Audit.SingleBook
open ClaimTransfer PriceMaxima OpeningRows PaymentWindow UnassignedPeak SnapshotBook
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (xs : List PricePoint)
variable (a : LedgerGrid.State price.chain)

theorem earlyTrace (early : cut.before (stamp price) = true)
    (actual : price.chain.atTime cut = .ok a) :
    trace price.chain (fun _ => true) cut (SeriesOpening.start price.chain) a := by
  obtain ⟨_,_,rs,h,e⟩ := ChainGrant.earlier price.chain _ a early actual
  have eq : rs.filter (fun _ => true) = rs := by
    clear h e
    induction rs <;> simp_all only [List.filter,if_true]
  exact ⟨rs,h,by rw [eq]; exact e⟩

theorem before (early : cut.before (stamp price) = true)
    (obs : price.observations cut none = .ok xs) (actual : price.chain.atTime cut = .ok a) :
    peak cut .prior xs = a.account.discharged := by
  refine window price cut xs a obs (fun _ => true) (SeriesOpening.start price.chain) (Nat.zero_le _)
    (earlyTrace price cut a early actual) ?_ (by simp)
  intro r v u state
  exact earlyTrace price _ u (PaymentPrefix.between _ _ _ v.2.1.2.1 early) state

theorem unassigned (no : price.chain.subsequent = []) (ok : price.grant cut = .ok none)
    (obs : price.observations cut none = .ok xs) (actual : price.chain.atTime cut = .ok a) :
    peak cut .prior xs = a.account.discharged := by
  cases t : cut.before (stamp price) with
  | true => exact before price cut xs a t obs actual
  | false =>
    obtain ⟨b,read,zero⟩ := RejectedMove.initial price cut no ok t
    have le := beforeLimit price cut xs obs t b read
    have base : b.account.discharged ≤ peak cut .prior xs := by
      simpa [Account.byPerformance,zero] using le
    refine window price cut xs a obs (SplitRun.later price.chain) b base
      (SplitRun.afterMove price no b read cut a t actual) ?_ ?_
    · intro r v u state
      have late : r.time.before (stamp price) = false := by
        simpa [SplitRun.later,OpeningTrace.early,stamp] using v.2.2
      exact SplitRun.afterMove price no b read _ u late state
    intro r outside u state
    have lt : r.time.before (stamp price) = true := by
      simpa [SplitRun.later,OpeningTrace.early,stamp] using outside
    exact Nat.le_trans (ChainGrant.limit price _ u b lt state read) (Nat.sub_le _ _)

theorem whole (no : price.chain.subsequent = []) (g : Option GrantedPart)
    (d : Discharge.Duty String P) (ok : price.snapshot cut = .ok (g,d))
    (actual : price.chain.atTime cut = .ok a) (n : Nat)
    (read : (book d).remaining d.target cut cut = .ok n) :
    n = a.account.remaining := by
  cases g with
  | some g => exact SingleReconciliation.whole price cut g a no d ok actual n read
  | none =>
    obtain ⟨points,obs,sum⟩ := balance price cut none d ok n read
    have grant := (price.snapshot_trace cut _ d ok).1
    change n + peak cut .prior points = _ at sum
    rw [unassigned price cut points a no grant obs actual] at sum
    exact Nat.add_right_cancel (sum.trans a.account.balanced.symm)

end Obligations.Audit.SingleBook
