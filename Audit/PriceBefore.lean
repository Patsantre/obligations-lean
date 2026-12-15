import Audit.PriceBounds

namespace Obligations.Audit.PriceBefore
open ClaimTransfer PriceObservations PriceMaxima PriceBounds ConfirmedCoverage CoverageMultiplicity
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Denominated P I) (cut : Moment) (xs : List PricePoint)

theorem prior (obs : c.observations cut none = .ok xs) (x : PricePoint) (m : x ∈ xs) :
    x.leg = .prior ∧ x.amount ≤ c.chain.base.claim.quantity := by
  rcases (observations c cut none xs obs x).mp m with ⟨r,_,_,p⟩ | ⟨bad,_⟩
  · unfold atRow at p
    split at p
    · contradiction
    rename_i st _
    simp [Denominated.points,Option.filter] at p
    subst x
    exact ⟨rfl,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq st.account.balanced)⟩
  contradiction

theorem balance (d : Discharge.Duty String P) (ok : c.snapshot cut = .ok (none,d))
    (obs : c.observations cut none = .ok xs) :
    net c.chain.base.claim.quantity (closed d.case cut cut) = peak cut .prior xs := by
  have bound : peak cut .prior xs ≤ c.chain.base.claim.quantity :=
    (upper _ _ _ _).mpr fun x m _ _ => (prior c cut xs obs x m).2
  obtain ⟨ys,h,e⟩ := summary cut c none d ok
  have eq := Except.ok.inj (h.symm.trans obs)
  subst ys
  let a := peak cut .prior xs
  have one : net c.chain.base.claim.quantity [⟨0,a⟩] = a := by
    have once : Once c.chain.base.claim.quantity [⟨0,a⟩] := by
      intro u _
      simp [hits,List.filter]
      split <;> simp
    rw [← (once_iff _ _).mp once]
    simp [gross,a,Nat.min_eq_right bound]
  refine (e _).trans (Eq.trans ?_ one)
  unfold net
  apply PortionPartitionConsistency.covered_ext
  intro u _ _
  apply Bool.eq_iff_iff.mpr
  rw [PriceMaxima.unit]
  have same : (∃ x ∈ xs, cut.before x.time = false ∧ PriceSteps.cumulative (c.scope none) x.leg x.amount u) ↔
      PriceSteps.cumulative (c.scope none) .prior a u := by
    rw [show a = peak cut .prior xs from rfl,maximum]
    constructor
    · rintro ⟨x,m,v,b⟩
      have leg := (prior c cut xs obs x m).1
      rw [leg] at b
      exact ⟨x,m,leg,v,b⟩
    · rintro ⟨x,m,leg,v,b⟩
      exact ⟨x,m,v,by rw [leg]; exact b⟩
  rw [same]
  simp [PriceSteps.cumulative,PricePoint.span]

end Obligations.Audit.PriceBefore
