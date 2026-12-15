import Audit.CapitalComplete
import Audit.BookReconcileLogExamples
import Audit.BookImputeBridge
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

def part (is : List K) (p : Nat) (a : K → Nat) :=
  sum a is = p ∧ ∀ k, k ∉ is → a k = 0

def fits (is : List K) (c : K → Nat) (p s : Nat) (a b : K → Nat) :=
  part is p a ∧ part is s b ∧ ∀ k, a k + b k ≤ c k

theorem feasible (is : List K) (c : K → Nat) (p s : Nat) (d : distinct is) :
    (∃ a b, fits is c p s a b) ↔ p + s ≤ sum c is := by
  constructor
  · rintro ⟨a,b,⟨ha,_⟩,⟨hb,_⟩,h⟩
    rw [←ha,←hb,←add]
    exact sum_le _ _ _ (fun k _ => h k)
  intro h
  obtain ⟨ha,la,za⟩ := fill_ok c is p d (by omega)
  have room := sub is c (fill c is p) (fun k _ => la k)
  obtain ⟨hb,lb,zb⟩ := fill_ok (fun k => c k - fill c is p k) is s d (by omega)
  refine ⟨_,_,⟨ha,za⟩,⟨hb,zb⟩,fun k => ?_⟩
  have := la k
  have := lb k
  omega

def off (i : K) (f : K → Nat) := fun k => if k = i then 0 else f k
def point (i : K) (n : Nat) := fun k => if k = i then n else 0

theorem apart (is : List K) (i : K) (d : distinct is) (m : i ∈ is) (f : K → Nat) :
    sum (off i f) is + f i = sum f is := by
  have eq : sum (point i (f i)) is = f i := by
    rw [CapitalReview.spike is d i m (point i (f i)) (fun k ne => if_neg (Ne.symm ne))]
    simp [point]
  calc
    _ = sum (off i f) is + sum (point i (f i)) is := by rw [eq]
    _ = _ := by
      rw [←add]
      apply sum_eq
      intro k _
      by_cases e : k = i <;> simp [off,point,e]

end Obligations.Audit.BookPayers
