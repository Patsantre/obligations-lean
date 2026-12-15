import Audit.BookBandsSort
namespace Obligations.Audit.BookBands
open Surety.Deadline

noncomputable section
open Classical

def count (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count P n + if P n then 1 else 0

theorem congr_count {P Q : Nat → Prop} (n : Nat) (h : ∀ i, i < n → (P i ↔ Q i)) :
    count P n = count Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,ih (fun i hi => h i (by omega)),propext (h n (by omega))]

theorem mono_count {P Q : Nat → Prop} (n : Nat) (h : ∀ i, i < n → P i → Q i) :
    count P n ≤ count Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count,count]
    apply Nat.add_le_add (ih (fun i hi => h i (by omega)))
    have e := h n (by omega)
    split <;> split <;> first | omega | contradiction | exact absurd (e (by assumption)) (by assumption)

theorem disjoint_count {P Q : Nat → Prop} (n : Nat) (h : ∀ i, i < n → P i → ¬Q i) :
    count (fun i => P i ∨ Q i) n = count P n + count Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count,count,ih (fun i hi => h i (by omega))]
    have e := h n (by omega)
    by_cases p : P n
    · simp [p,e p]; omega
    simp [p,Nat.add_assoc]

theorem interval_count (a b n : Nat) :
    count (fun i => a ≤ i ∧ i < b) n = min n b - a := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih]
    split <;> omega

theorem empty_count (n : Nat) : count (fun _ => False) n = 0 := by
  induction n <;> simp_all [count]

end

def inside (x : Band) (i : Nat) := x.first ≤ i ∧ i < x.past
def hit (xs : List Band) (i : Nat) := ∃ x ∈ xs, inside x i

theorem hit_cons (b : Band) (xs : List Band) (i : Nat) :
    hit (b::xs) i ↔ inside b i ∨ hit xs i := by
  simp [hit,List.mem_cons,or_and_right,exists_or]

end Obligations.Audit.BookBands
