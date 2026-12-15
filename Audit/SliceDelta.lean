import Audit.AssignedOrigin

namespace Obligations.Audit.SliceDelta
open AssignedExecution AssignedCoverage AssignedSlices ConfirmedCoverage PortionPartitionConsistency
open ClaimTransfer (GrantedPart)
open PriceMaxima
open Subsidiary (Portion)
open Surety (Moment)

def added (lo hi : Nat) (old final : List Portion) :=
  unitSum (fun u => if final.any (·.has u) && !old.any (·.has u) then 1 else 0) lo (hi-lo)

theorem shrink (lo hi : Nat) (old final : List Portion) (keep : ∀ p ∈ old, p ∈ final) :
    rest lo hi final + added lo hi old final = rest lo hi old := by
  have count : (Portion.mk lo hi).covered final =
      (Portion.mk lo hi).covered old + added lo hi old final := by
    rw [covered_exact,covered_exact]
    unfold added
    dsimp only
    generalize hi-lo = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unitSum,unitSum,unitSum,ih]
      cases h : old.any (·.has (lo+n)) with
      | false => simp; omega
      | true =>
        obtain ⟨p,m,inside⟩ := List.any_eq_true.mp h
        have yes : final.any (·.has (lo+n)) = true := List.any_eq_true.mpr ⟨p,keep p m,inside⟩
        simp [yes]; omega
  have bound : (Portion.mk lo hi).covered final ≤ hi-lo := BookCoverage.covered_le _ _
  unfold rest
  omega

variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (valid : shared a o)
variable (g : GrantedPart) (d : Discharge.Duty String P)
variable (snap : a.history.price.snapshot a.cut = .ok (some g,d))

theorem base :
    let old := closed d.case a.cut a.cut
    rest 0 g.part.lo old = 0 ∧ rest g.part.lo g.part.hi old = o.holderBefore ∧
      rest g.part.hi (face a) old = o.retained := by
  obtain ⟨t,state,arrival,actual,_,_,_,_,_,kept,before⟩ :=
    AssignedSetoff.assessed_on a.history.price a.history.other a.history.basis a.history.notice a.reading.1
      a.history.awareness a.reading.2 o ((AssignedExecution.exact a o date).mp valid)
  cases Option.some.inj (date.1.symm.trans arrival)
  obtain ⟨xs,obs,same⟩ := summary a.cut a.history.price _ d snap
  have grant := (a.history.price.snapshot_trace a.cut _ d snap).1
  obtain ⟨left,right,_⟩ := ChainReconciliation.shares _ _ _ _ grant xs obs actual
  obtain ⟨p,q,r,_⟩ := ChainSlices.pieces a.cut xs g.part _
    (ChainBalance.bounds _ _ _ grant xs obs) (PriorPeak.exact _ _ _ grant xs obs)
  dsimp only
  unfold rest at p q r ⊢
  rw [same,same,same]
  exact ⟨p,q.trans (left.trans before.symm),r.trans (right.trans kept.symm)⟩

variable (c : Delay.Case String P) (hist : history a o = .ok c)
def gain (lo hi : Nat) := added lo hi (closed d.case a.cut a.cut) (closed c a.cut a.knownThrough)

theorem balance (n pre buyer seller : Nat) (full : priceRead a o = .ok n)
    (early : slice a o 0 g.part.lo = .ok pre) (sold : slice a o g.part.lo g.part.hi = .ok buyer)
    (own : slice a o g.part.hi (face a) = .ok seller) :
    pre = 0 ∧ buyer + gain a d c g.part.lo g.part.hi = o.holderBefore ∧
      seller + gain a d c g.part.hi (face a) = o.retained ∧ n = buyer + seller := by
  have start := base a o date valid g d snap
  obtain ⟨w,h,plain,_⟩ := observed a o date valid n full
  cases Except.ok.inj (hist.symm.trans h)
  have found := AssignedDelta.duty a o d c date valid ⟨_,snap⟩ hist
  have keep := BookGrowth.preserve _ _ _ _ _ _ found hist
  have sub : ∀ p ∈ closed d.case a.cut a.cut, p ∈ closed c a.cut a.knownThrough := by
    rw [date.2] at keep ⊢; exact keep
  have grant := (a.history.price.snapshot_trace a.cut _ d snap).1
  have hi := ChainGrant.nominal _ _ _ grant
  obtain ⟨_,xs,obs,_⟩ := a.history.price.snapshot_trace a.cut _ d snap
  have lo := (ChainBalance.bounds _ _ _ grant xs obs).2.1
  have sum := parts a o date valid _ _ n pre buyer seller lo hi full early sold own
  obtain ⟨_,_,_,fr,_⟩ := valid
  have calcPart (l r v : Nat) (ok : slice a o l r = .ok v) :
      v + gain a d c l r = rest l r (closed d.case a.cut a.cut) := by
    unfold slice Setoff.Result.remaining at ok
    rw [fr.1] at ok
    rw [part _ _ _ _ _ hist plain (by rw [date.2]; simp [Moment.before]) l r v ok]
    exact shrink _ _ _ _ sub
  have z := (calcPart _ _ _ early).trans start.1
  exact ⟨by omega,(calcPart _ _ _ sold).trans start.2.1,
    (calcPart _ _ _ own).trans start.2.2,by omega⟩

end Obligations.Audit.SliceDelta
