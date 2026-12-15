import Audit.StageDates
import Audit.SinglePeaks

namespace Obligations.Audit.IdentityPeak
open ClaimTransfer PriceMaxima PriceObservations StageBound
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart) (xs : List PricePoint)

theorem exactAmount (grant : price.grant cut = .ok (some g))
    (obs : price.observations cut (some g) = .ok xs) :
    ∃ b, price.chain.lastMoveState cut = .ok b ∧ peak cut .identity xs = b.account.byIdentity ∧
      (0 < b.account.byIdentity → b.account.holderBalance = 0) := by
  obtain ⟨first,tail,_,transfers,_⟩ := GrantBound.origin price cut g grant
  have copy := transfers
  unfold Series.transfersAt at copy
  obtain ⟨b,h,e⟩ := (FileFlow.bind_ok ..).mp copy
  have same : accepted b.stages = first :: tail := Except.ok.inj e
  have bound := SeriesBound.lastMove price.chain cut b h
  unfold Bound at bound
  rw [same] at bound
  obtain ⟨stage,dates⟩ := StageDates.lastMove price.chain cut b h
  refine ⟨b,h,Nat.le_antisymm ?_ ?_,?_⟩
  · rw [PriceBounds.upper]
    intro x mem leg _
    rcases (observations price cut (some g) xs obs x).mp mem with ⟨r,_,_,p⟩ | ⟨_,m⟩
    · unfold atRow at p
      split at p
      · contradiction
      unfold Denominated.points at p
      cases lt : r.time.before g.time <;> simp [Option.filter,lt] at p
      · rcases p with rfl | rfl <;> contradiction
      subst x
      contradiction
    rw [transfers] at m
    obtain ⟨s,a,rfl⟩ := m
    exact bound.2.2 s a
  · rcases stage with zero | ⟨_,x,m,yes,amt⟩
    · rw [zero]; exact Nat.zero_le _
    have member : x ∈ first :: tail := by rw [←same]; exact List.mem_filter.mpr ⟨m,yes⟩
    have hit : x.identityPoint ∈ xs := (observations price cut _ xs obs _).mpr
      (.inr ⟨rfl,by rw [transfers]; exact ⟨x,member,rfl⟩⟩)
    rw [←amt]
    exact (PriceBounds.upper cut .identity xs _).mp (Nat.le_refl _) x.identityPoint hit rfl (dates x m)
  · intro positive
    rcases stage with zero | ⟨empty,_⟩
    · omega
    exact empty

end Obligations.Audit.IdentityPeak
