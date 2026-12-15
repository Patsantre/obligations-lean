import Audit.BookPromiseAmount
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

variable (r : Feed K) (d : Nat)

theorem above (q : Quantity K) (x n : Nat)
    (h : weight r d q + n < x) (g : 0 < slope r d q) :
    n < value r d x q := by
  have b := (error_bound r d q x).2
  have m := Nat.mul_le_mul_right x (show 1 ≤ slope r d q from g)
  rw [Nat.one_mul] at m
  omega

theorem compare_tail (a b : Quantity K) (x : Nat)
    (h : weight r d a + weight r d b ≤ x) (g : slope r d a < slope r d b) :
    value r d x a ≤ value r d x b := by
  have p := (error_bound r d a x).1
  have q := (error_bound r d b x).2
  have z := Nat.mul_le_mul_right x (show slope r d a + 1 ≤ slope r d b from g)
  rw [Nat.add_mul,Nat.one_mul] at z
  omega

theorem linear (q : Quantity K) (x : Nat) (h : weight r d q ≤ x) :
    value r d (x+1) q = value r d x q + slope r d q := by
  induction q with
  | fixed _ => simp [value,slope]
  | observed k => cases e : r k d <;> simp [value,slope,e]
  | add a b ia ib =>
    simp only [weight] at h
    simp only [value,slope,ia (by omega),ib (by omega)]
    omega
  | subtract a b ia ib =>
    simp only [weight] at h
    simp only [value,slope,ia (by omega),ib (by omega)]
    by_cases g : slope r d a < slope r d b
    · have := compare_tail r d a b x h g
      omega
    by_cases k : slope r d b < slope r d a
    · have := compare_tail r d b a x (by omega) k
      omega
    omega
  | atMost c a ia =>
    simp only [weight] at h
    simp only [value,slope,ia (by omega)]
    by_cases g : slope r d a = 0
    · simp [g]
    have b := (error_bound r d a x).2
    have m := Nat.mul_le_mul_right x (show 1 ≤ slope r d a by omega)
    rw [Nat.one_mul] at m
    omega
  | fromDay start a b ia ib =>
    by_cases e : d < start <;> simp [value,slope,weight,e] at h ⊢
    · exact ia h
    exact ib h

theorem constant_tail (q : Quantity K) (x y : Nat)
    (h : weight r d q ≤ x) (le : x ≤ y) (z : slope r d q = 0) :
    value r d y q = value r d x q := by
  induction le with
  | refl => rfl
  | step hn ih => rw [linear r d q _ (Nat.le_trans h hn),z,ih,Nat.add_zero]

end Obligations.Audit.BookPromise
