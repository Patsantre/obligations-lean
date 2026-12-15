import Audit.SliceDelta

namespace Obligations.Audit.AssignedPortions
open AssignedExecution AssignedCoverage AssignedSlices ConfirmedCoverage PortionPartitionConsistency
open ClaimTransfer (GrantedPart)
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (valid : shared a o)
variable (g : GrantedPart) (d : Discharge.Duty String P)
variable (snap : a.history.price.snapshot a.cut = .ok (some g,d))
variable (c : Delay.Case String P) (hist : history a o = .ok c)

def confined := (AssignedDelta.entries o).all (fun p => g.part.lo ≤ p.lo && p.hi ≤ g.part.hi)

theorem sellerStable (listed : AssignedOrigin.listed a o = true) (inside : confined o g = true) :
    SliceDelta.gain a d c g.part.hi (face a) = 0 := by
  have found := AssignedDelta.duty a o d c date valid ⟨_,snap⟩ hist
  have keep := BookGrowth.preserve _ _ _ _ _ _ found hist
  have sub : ∀ p ∈ closed d.case a.cut a.cut, p ∈ closed c a.cut a.knownThrough := by
    rw [date.2] at keep ⊢; exact keep
  have no := AssignedOrigin.noExtra a o date valid d c ⟨_,snap⟩ hist listed
  have only := (JournalDelta.otherZero (face a) (closed d.case a.cut a.cut)
    (closed c a.cut a.knownThrough) (AssignedDelta.entries o)).mp no
  have eq : (Subsidiary.Portion.mk g.part.hi (face a)).covered (closed d.case a.cut a.cut) =
      (Subsidiary.Portion.mk g.part.hi (face a)).covered (closed c a.cut a.knownThrough) := by
    apply covered_ext
    intro u lo hi
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      obtain ⟨p,m,h⟩ := List.any_eq_true.mp yes
      exact List.any_eq_true.mpr ⟨p,sub p m,h⟩
    intro yes
    rcases only u hi yes with h | h
    · exact h
    obtain ⟨p,m,h⟩ := List.any_eq_true.mp h
    have le := List.all_eq_true.mp inside p m
    change g.part.hi ≤ u at lo
    simp [Subsidiary.Portion.has] at h le
    omega
  have amount := SliceDelta.shrink g.part.hi (face a) _ _ sub
  unfold rest at amount
  rw [eq] at amount
  unfold SliceDelta.gain
  omega

theorem reconcile (listed : AssignedOrigin.listed a o = true) (inside : confined o g = true)
    (verified : (AssignedDelta.report a o d c).recordsVerified = true)
    (n pre buyer seller : Nat) (full : priceRead a o = .ok n)
    (early : slice a o 0 g.part.lo = .ok pre) (sold : slice a o g.part.lo g.part.hi = .ok buyer)
    (own : slice a o g.part.hi (face a) = .ok seller) :
    let r := AssignedDelta.report a o d c
    pre = 0 ∧ seller = o.retained ∧ buyer = o.holderRemaining + r.repeats + r.alreadyClosed ∧
      (buyer = o.holderRemaining ↔ r.repeats = 0 ∧ r.alreadyClosed = 0) := by
  obtain ⟨zero,_,kept,sum⟩ := SliceDelta.balance a o date valid g d snap c hist n pre buyer seller full early sold own
  rw [sellerStable a o date valid g d snap c hist listed inside,Nat.add_zero] at kept
  have all := (AssignedOrigin.exact a o date valid d c ⟨_,snap⟩ hist listed verified n full).1
  dsimp only
  exact ⟨zero,kept,by omega,by omega⟩

end Obligations.Audit.AssignedPortions
