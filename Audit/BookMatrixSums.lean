import Audit.PluralConsistency
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

abbrev Vector (n : Nat) := Fin n → Nat
abbrev Matrix (n m : Nat) := Fin n → Fin m → Nat

def drop (v : Vector n) (i : Fin n) : Vector n := fun j => if j = i then 0 else v j
def single (i : Fin n) (x : Nat) : Vector n := fun j => if j = i then x else 0

theorem point (i : Fin n) (x : Nat) : sumMembers n (single i x) = x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sumMembers,single,Fin.succ_ne_zero,sumConstant]
    simp [sumMembers,single,Ne.symm (Fin.succ_ne_zero j)]
    exact ih j

theorem plus (x y : Vector n) :
    sumMembers n (fun i => x i + y i) = sumMembers n x + sumMembers n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t := ih (fun i => x i.succ) (fun i => y i.succ)
    simp only [sumMembers]
    rw [t]
    omega

theorem erase (x : Vector n) (i : Fin n) :
    sumMembers n (drop x i) + x i = sumMembers n x := by
  have e : (fun j => drop x i j + single i (x i) j) = x := by
    funext j
    by_cases h : j = i <;> simp [drop,single,h]
  have p := plus (drop x i) (single i (x i))
  rw [e,point] at p
  exact p.symm

theorem le_total (x : Vector n) (i : Fin n) : x i ≤ sumMembers n x := by
  have := erase x i
  omega

theorem minus (x y : Vector n) (h : ∀ i, y i ≤ x i) :
    sumMembers n (fun i => x i - y i) + sumMembers n y = sumMembers n x := by
  rw [← plus]
  simp [Nat.sub_add_cancel (h _)]

def fill : (n : Nat) → Vector n → Nat → Vector n
  | 0, _, _ => Fin.elim0
  | n+1, x, cash => Fin.cases (min cash (x 0))
      (fill n (fun i => x i.succ) (cash-x 0))

theorem fill_spec (x : Vector n) (cash : Nat) :
    (∀ i, fill n x cash i ≤ x i) ∧ sumMembers n (fill n x cash) = min cash (sumMembers n x) := by
  induction n generalizing cash with
  | zero => exact ⟨fun i => Fin.elim0 i,by simp [sumMembers]⟩
  | succ n ih =>
    obtain ⟨cap,amt⟩ := ih (fun i => x i.succ) (cash-x 0)
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.min_le_right ..
      exact cap j
    simp only [sumMembers,fill,Fin.cases_zero,Fin.cases_succ]
    rw [amt]
    omega

end Obligations.Audit.BookMatrix
