import Audit.PriceBalance

namespace Obligations.Audit.PriceBounds
open ClaimTransfer PriceObservations PriceMaxima PriceBalance
open Surety (Moment)
variable (cut : Moment)

theorem upper (k : PriceLeg) (xs : List PricePoint) (n : Nat) :
    peak cut k xs ≤ n ↔ ∀ x ∈ xs, x.leg = k → cut.before x.time = false → x.amount ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    rw [peak]
    by_cases v : x.leg = k ∧ cut.before x.time = false
    · simp [v,v.1,v.2,ih,Nat.max_le]
    · rw [if_neg v,ih]
      simp
      exact fun _ a b => False.elim (v ⟨a,b⟩)

variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Denominated P I) (g : Option GrantedPart) (xs : List PricePoint)

theorem limits (obs : c.observations cut g = .ok xs) :
    peak cut .acquired xs ≤ (c.scope g).hi - (c.scope g).lo ∧
    peak cut .retained xs ≤ c.chain.base.claim.quantity - (c.scope g).hi := by
  rw [upper,upper]
  constructor <;> intro x m leg _ <;>
    rcases (observations c cut g xs obs x).mp m with ⟨r,_,_,p⟩ | ⟨_,t⟩
  all_goals
    first
    | split at t
      · contradiction
      obtain ⟨s,_,rfl⟩ := t
      contradiction
    | unfold atRow at p
      split at p
      · contradiction
      unfold Denominated.points at p
      cases g with
      | none => simp [Option.filter] at p; subst x; contradiction
      | some a =>
        cases h : r.time.before a.time <;> simp [Option.filter,h] at p
        · rcases p with rfl | rfl <;> simp [Denominated.scope] at leg ⊢ <;> omega
        · subst x; contradiction

theorem remaining (obs : c.observations cut g = .ok xs) :
    fits cut (c.scope g) xs c.chain.base.claim.quantity ↔
      (c.scope g).hi ≤ c.chain.base.claim.quantity ∧
      peak cut .prior xs ≤ (c.scope g).lo ∧
      (c.scope g).lo + peak cut .identity xs ≤ (c.scope g).hi := by
  have bounds := limits cut c g xs obs
  unfold fits
  omega

end Obligations.Audit.PriceBounds
