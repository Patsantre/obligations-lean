import Audit.BookMatrixSums
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

def realizes (r : Vector n) (c : Vector m) (x : Matrix n m) :=
  (∀ i, sumMembers m (x i) = r i) ∧ (∀ j, sumMembers n (fun i => x i j) = c j)

def build : (n : Nat) → Vector n → Vector m → Matrix n m
  | 0, _, _ => Fin.elim0
  | n+1, r, c =>
    let head := fill m c (r 0)
    Fin.cases head (build n (fun i => r i.succ) (fun j => c j - head j))

theorem built (r : Vector n) (c : Vector m) (eq : sumMembers n r = sumMembers m c) :
    realizes r c (build n r c) := by
  induction n generalizing c with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,fun j => ?_⟩
    have := le_total c j
    rw [← eq,sumMembers] at this
    exact (Nat.eq_zero_of_le_zero this).symm
  | succ n ih =>
    let h := fill m c (r 0)
    obtain ⟨cap,amt⟩ := fill_spec c (r 0)
    have exactHead : sumMembers m h = r 0 := amt.trans (Nat.min_eq_left (eq ▸ le_total r 0))
    have less := minus c h cap
    rw [sumMembers] at eq
    obtain ⟨rows,cols⟩ := ih (fun i => r i.succ) (fun j => c j - h j) (by omega)
    constructor
    · intro i
      exact Fin.cases (motive := fun i => sumMembers m (build (n+1) r c i) = r i) exactHead rows i
    intro j
    change h j + sumMembers n (fun i => build n (fun k => r k.succ) (fun k => c k - h k) i j) = c j
    rw [cols,Nat.add_sub_of_le (cap j)]

theorem exchange (x : Matrix n m) :
    sumMembers n (fun i => sumMembers m (x i)) =
      sumMembers m (fun j => sumMembers n (fun i => x i j)) := by
  induction n with
  | zero => simp [sumMembers,sumConstant]
  | succ n ih =>
    simp only [sumMembers]
    rw [plus,ih (fun i => x i.succ)]

theorem feasible (r : Vector n) (c : Vector m) :
    (∃ x, realizes r c x) ↔ sumMembers n r = sumMembers m c := by
  constructor
  · rintro ⟨x,a,b⟩
    simpa only [a,b] using exchange x
  exact fun eq => ⟨_,built r c eq⟩

end Obligations.Audit.BookMatrix
