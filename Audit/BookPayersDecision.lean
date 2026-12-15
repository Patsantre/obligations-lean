import Audit.BookPayersRange
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

def forced (total here p s : Nat) :=
  p + s ≤ total ∧ (here = 0 ∨ here = total ∨ p+s = 0 ∨
    (p+s = total ∧ (p = 0 ∨ s = 0)))

def uniquePair (R : Nat → Nat → Prop) :=
  ∃ x y, R x y ∧ ∀ a b, R a b → a = x ∧ b = y

theorem boundary (n k p s : Nat) (h : k ≤ n) :
    uniquePair (bounds n k p s) ↔ forced n k p s := by
  constructor
  · rintro ⟨x,y,ok,all⟩
    unfold bounds at ok
    have le : p+s ≤ n := by omega
    have top := all (min p k) (min s (k-p)) (by unfold bounds;omega)
    have swap := all (min p (k-s)) (min s k) (by unfold bounds;omega)
    have low := all (p-(n-k)) (s-((n-k)-p)) (by unfold bounds;omega)
    unfold forced
    omega
  rintro ⟨le,cond⟩
  refine ⟨min p k,min s (k-p),by unfold bounds;omega,?_⟩
  intro a b fit
  unfold bounds at fit
  omega

theorem unique_iff (is : List K) (c : K → Nat) (i : K) (d : distinct is) (m : i ∈ is)
    (p s : Nat) :
    uniquePair (possible is c p s i) ↔ forced (sum c is) (c i) p s := by
  have h := apart is i d m c
  have eq : possible is c p s i = bounds (sum c is) (c i) p s :=
    funext fun x => funext fun y => propext (range_iff is c i d m p s x y)
  rw [eq,boundary _ _ _ _ (by omega)]

end Obligations.Audit.BookPayers
