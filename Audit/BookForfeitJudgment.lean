import Audit.BookForfeitAward
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

theorem amount_iff (a : Accrued) (c : Option Contribution404) (r : Nat) (h : residual a c r)
    (f : Findings) (limit : Nat) (u : MinimumUnitReading) (n : Nat) :
    decideAmount a c f (some n) limit u = .ok ⟨a.amount,r,n⟩ ↔
      permits r limit (f.review a.origin) u n := by
  rw [cut a c r h, ← single]
  cases e : decideAmount ⟨a.origin,r⟩ none f (some n) limit u with
  | error _ => simp [Except.map]
  | ok d =>
    have hd : d.accrued = r := by
      simp only [decideAmount,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at e
      repeat' first | split at e | contradiction
      all_goals cases e <;> first | rfl | omega
    cases d
    simp_all [Except.map]

def blocked (r limit : Nat) (v : Review) (u : MinimumUnitReading) :=
  (r ≠ 0 ∧ v = .classifyIncrease) ∨
  (v = .mayReduce ∧ r = 1 ∧ limit = 0 ∧ u = .bookGap)

theorem existence (a : Accrued) (c : Option Contribution404) (r : Nat) (h : residual a c r)
    (f : Findings) (limit : Nat) (u : MinimumUnitReading) :
    (∃ n, decideAmount a c f (some n) limit u = .ok ⟨a.amount,r,n⟩) ↔
      ¬ blocked r limit (f.review a.origin) u := by
  simp only [amount_iff a c r h,blocked]
  cases f.review a.origin with
  | noGround => exact ⟨by simp, fun _ => ⟨r,by simp [permits]⟩⟩
  | classifyIncrease =>
    by_cases z : r = 0 <;> simp [permits,z]
  | mayReduce =>
    constructor
    · rintro ⟨n,hp⟩
      cases u <;> simp_all [permits] <;> split at hp <;> omega
    intro ok
    refine ⟨max 1 (min r limit) - (if r = 0 then 1 else 0),?_⟩
    cases u <;> simp_all [permits] <;> omega

theorem offset_loss (a r n l : Nat) :
    let comp := (Decision.mk a r n).compensation .offset l
    comp.penalty + comp.damages = max n l ∧
    (n ≤ r → comp.damages - (l-r) = min r l - min n l) := by
  simp only [Decision.compensation,DamagesRule.split]
  omega

end Obligations.Audit.BookForfeit
