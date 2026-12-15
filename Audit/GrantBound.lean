import Audit.SeriesBound
import Audit.PriceBounds

namespace Obligations.Audit.GrantBound
open ClaimTransfer PriceMaxima PriceBounds PriceObservations PriceBalance
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Denominated P I) (cut : Moment) (g : GrantedPart)

def before (time : Moment) :=
  {c.chain with base := {c.chain.base with payments := c.chain.base.payments.filter (fun row => row.time.before time)}}

theorem origin (ok : c.grant cut = .ok (some g)) :
    ∃ first tail state, c.chain.transfersAt cut = .ok (first :: tail) ∧
      g.time = first.proposal.move.effective ∧
      (before c g.time).atTime g.time = .ok state ∧
      g.part.lo = state.account.byPerformance ∧
      g.part.hi = g.part.lo + first.quantity := by
  unfold Denominated.grant at ok
  obtain ⟨ss,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  cases ss with
  | nil => simp [pure,Except.pure] at e
  | cons first tail =>
    let t := first.proposal.move.effective
    cases read : (before c t).atTime t with
    | error =>
      unfold before at read
      simp [t] at read
      simp [read,bind,Except.bind,Except.map] at e
    | ok state =>
      have actual := read
      unfold before at read
      simp [t] at read
      simp [read,bind,Except.bind,Except.map,pure,Except.pure] at e
      subst g
      refine ⟨first,tail,state,h,rfl,actual,?_,rfl⟩
      have bal : state.account.remaining + state.account.discharged = c.chain.base.claim.quantity :=
        state.account.balanced
      dsimp only [Account.byPerformance]
      omega

theorem identity (ok : c.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : c.observations cut (some g) = .ok xs) :
    g.part.lo + peak cut .identity xs ≤ g.part.hi := by
  obtain ⟨first,tail,_,h,_,_,_,width⟩ := origin c cut g ok
  rw [width]
  apply Nat.add_le_add_left
  rw [upper]
  intro x mem leg _
  rcases (observations c cut (some g) xs obs x).mp mem with ⟨r,_,_,p⟩ | ⟨_,m⟩
  · unfold atRow at p
    split at p
    · contradiction
    unfold Denominated.points at p
    split at p <;> simp at p
    · subst x; contradiction
    rcases p with rfl | rfl <;> contradiction
  rw [h] at m
  obtain ⟨s,a,rfl⟩ := m
  exact (SeriesBound.transfers c.chain cut first tail h).2 s a

theorem checks (ok : c.grant cut = .ok (some g)) (xs : List PricePoint)
    (obs : c.observations cut (some g) = .ok xs) :
    fits cut g.part xs c.chain.base.claim.quantity ↔
      g.part.hi ≤ c.chain.base.claim.quantity ∧ peak cut .prior xs ≤ g.part.lo := by
  have eq := remaining cut c (some g) xs obs
  simp [Denominated.scope,identity c cut g ok xs obs] at eq
  exact eq

end Obligations.Audit.GrantBound
