import Audit.PortionPartitionConsistency

namespace Obligations.Audit.CoverageMultiplicity
open PortionPartitionConsistency
open Subsidiary (Portion)

def hits (xs : List Portion) (u : Nat) := (xs.filter (·.has u)).length

def gross (face : Nat) : List Portion → Nat
  | [] => 0
  | x :: xs => (min face x.hi - x.lo) + gross face xs

def net (face : Nat) (xs : List Portion) := (Portion.mk 0 face).covered xs
def excess (face : Nat) (xs : List Portion) := gross face xs - net face xs
def Once (face : Nat) (xs : List Portion) := ∀ u, u < face → hits xs u ≤ 1

private theorem sum_add (f g : Nat → Nat) (n : Nat) :
    unitSum (fun u => f u + g u) 0 n = unitSum f 0 n + unitSum g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unitSum,ih]; omega

theorem gross_units (n : Nat) (xs : List Portion) : gross n xs = unitSum (hits xs) 0 n := by
  induction xs with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => rw [unitSum,← ih]; rfl
  | cons x xs ih =>
    have step : hits (x :: xs) = fun u => (if x.has u then 1 else 0) + hits xs u := by
      funext u
      cases h : x.has u <;> simp [hits,List.filter,h,Nat.add_comm]
    rw [step,sum_add,unitSum_piece,← ih,gross]
    simp

private theorem nonzero (xs : List Portion) (u : Nat) :
    xs.any (·.has u) = true ↔ 0 < hits xs u := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    cases h : x.has u <;> simp [List.any,List.filter,h,hits] at ih ⊢
    exact ih

theorem extra_units (n : Nat) (xs : List Portion) :
    gross n xs = net n xs + unitSum (fun u => hits xs u - 1) 0 n := by
  have split : hits xs = fun u => (if xs.any (·.has u) then 1 else 0) + (hits xs u - 1) := by
    funext u
    have h := nonzero xs u
    split
    · rename_i yes; have := h.mp yes; omega
    · rename_i no; have := mt h.mpr no; omega
  rw [gross_units]
  unfold net
  rw [covered_exact]
  exact (congrArg (fun f => unitSum f 0 n) split).trans (sum_add _ _ n)

theorem gross_eq (n : Nat) (xs : List Portion) : gross n xs = net n xs + excess n xs := by
  unfold excess
  have h := extra_units n xs
  omega

theorem once_iff (n : Nat) (xs : List Portion) : Once n xs ↔ gross n xs = net n xs := by
  have cancel (a b : Nat) : a + b = a ↔ b = 0 := by omega
  rw [extra_units,cancel]
  induction n with
  | zero => simp [Once,unitSum,Nat.not_lt_zero]
  | succ n ih =>
    have last : Once (n+1) xs ↔ Once n xs ∧ hits xs n ≤ 1 := by
      constructor
      · exact fun h => ⟨fun u hu => h u (by omega),h n (by omega)⟩
      · rintro ⟨h,last⟩ u hu
        by_cases e : u = n
        · exact e.symm ▸ last
        · exact h u (by omega)
    rw [last,unitSum,Nat.zero_add]
    constructor
    · rintro ⟨prior,small⟩
      have := ih.mp prior
      omega
    · intro eq
      exact ⟨ih.mpr (by omega),by omega⟩

end Obligations.Audit.CoverageMultiplicity
