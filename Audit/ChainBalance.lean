import Audit.ChainGrant
import Audit.PriceBefore

namespace Obligations.Audit.ChainBalance
open ClaimTransfer GrantBound PriceMaxima PriceBalance PriceObservations ConfirmedCoverage CoverageMultiplicity
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment)

theorem prior (g : GrantedPart)
    (ok : price.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : price.observations cut (some g) = .ok xs) :
    peak cut .prior xs ≤ g.part.lo := by
  obtain ⟨first,tail,b,h,time,read,lo,_⟩ := origin price cut g ok
  have eq := (ChainGrant.firstRead price cut first tail h).1
  rw [eq] at time
  rw [PriceBounds.upper]
  intro x mem leg _
  rcases (observations price cut (some g) xs obs x).mp mem with ⟨r,_,_,p⟩ | ⟨_,m⟩
  · unfold atRow at p
    split at p
    · contradiction
    rename_i s state
    unfold Denominated.points at p
    cases lt : r.time.before g.time <;> simp [Option.filter,lt] at p
    · rcases p with rfl | rfl <;> contradiction
    subst x
    rw [lo]
    rw [time] at lt read
    exact ChainGrant.limit price _ s b lt state read
  rw [h] at m
  obtain ⟨_,_,rfl⟩ := m
  contradiction

theorem bounds (g : GrantedPart)
    (ok : price.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : price.observations cut (some g) = .ok xs) :
    fits cut g.part xs price.chain.base.claim.quantity :=
  (checks price cut g ok xs obs).mpr
    ⟨ChainGrant.nominal price cut g ok,prior price cut g ok xs obs⟩

def amount (g : Option GrantedPart) (xs : List PricePoint) :=
  match g with
  | none => peak cut .prior xs
  | some grant => total cut grant.part xs

theorem snapshot (g : Option GrantedPart)
    (d : Discharge.Duty String P) (ok : price.snapshot cut = .ok (g,d)) :
    ∃ xs, price.observations cut g = .ok xs ∧
      net price.chain.base.claim.quantity (closed d.case cut cut) = amount cut g xs := by
  obtain ⟨grant,xs,obs,_⟩ := price.snapshot_trace cut g d ok
  refine ⟨xs,obs,?_⟩
  cases g with
  | none => exact PriceBefore.balance price cut xs d ok obs
  | some g =>
    exact PriceBalance.snapshot cut xs price (some g) d ok obs (bounds price cut g grant xs obs)

end Obligations.Audit.ChainBalance
