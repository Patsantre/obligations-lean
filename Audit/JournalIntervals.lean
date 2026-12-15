import Audit.AssignedPortions

namespace Obligations.Audit.JournalIntervals
open CoverageMultiplicity JournalDelta
open Subsidiary (Portion)
variable (face : Nat)

def clear (p q : Portion) := decide (min face (min p.hi q.hi) ≤ max p.lo q.lo)
def separate (xs ys : List Portion) := xs.all fun x => ys.all (clear face x)
def disjoint : List Portion → Bool
  | [] => true
  | x :: xs => xs.all (clear face x) && disjoint xs

theorem clear_iff (p q : Portion) :
    clear face p q = true ↔ ∀ u, u < face → p.has u = true → q.has u = false := by
  simp only [clear,decide_eq_true_eq]
  constructor
  · intro le u lt inside
    cases h : q.has u
    · rfl
    simp [Portion.has] at h inside
    omega
  intro h
  by_cases le : min face (min p.hi q.hi) ≤ max p.lo q.lo
  · exact le
  have bad := h (max p.lo q.lo) (by omega) (by simp [Portion.has]; omega)
  have yes : q.has (max p.lo q.lo) = true := by simp [Portion.has]; omega
  rw [yes] at bad; contradiction

theorem separate_iff (xs ys : List Portion) :
    separate face xs ys = true ↔ priorOverlap face ys xs = 0 := by
  rw [priorOverlap,tallyZero]
  constructor
  · intro ok u lt
    cases a : hit xs u <;> cases b : hit ys u <;> first | rfl | skip
    obtain ⟨x,m,xh⟩ := List.any_eq_true.mp a
    obtain ⟨y,n,yh⟩ := List.any_eq_true.mp b
    have le := List.all_eq_true.mp (List.all_eq_true.mp ok x m) y n
    have no := (clear_iff face x y).mp le u lt xh
    rw [yh] at no; contradiction
  intro no
  refine List.all_eq_true.mpr (fun x m => List.all_eq_true.mpr (fun y n => ?_))
  apply (clear_iff face x y).mpr
  intro u lt h
  cases e : y.has u with
  | false => rfl
  | true =>
    have a : hit xs u = true := List.any_eq_true.mpr ⟨x,m,h⟩
    have b : hit ys u = true := List.any_eq_true.mpr ⟨y,n,e⟩
    have bad := no u lt
    rw [a,b] at bad
    contradiction

private theorem zero (xs : List Portion) (u : Nat) :
    hits xs u = 0 ↔ ∀ p ∈ xs, p.has u = false := by
  induction xs with
  | nil => simp [hits]
  | cons p ps ih =>
    cases h : p.has u <;> simp [hits,List.filter,h] at ih ⊢
    exact ih

theorem disjoint_iff (xs : List Portion) : disjoint face xs = true ↔ Once face xs := by
  induction xs with
  | nil => simp [disjoint,Once,hits]
  | cons p ps ih =>
    rw [disjoint,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨ok,tail⟩ u lt
      cases h : p.has u with
      | false => simpa [hits,List.filter,h] using tail u lt
      | true =>
        have none := (zero ps u).mpr (fun y m =>
          (clear_iff face p y).mp (List.all_eq_true.mp ok y m) u lt h)
        simp [hits,List.filter,h] at none ⊢
        exact none
    intro all
    constructor
    · refine List.all_eq_true.mpr (fun y m => (clear_iff face p y).mpr ?_)
      intro u lt h
      have le := all u lt
      have none : hits ps u = 0 := by simp [hits,List.filter,h] at le ⊢; exact le
      exact (zero ps u).mp none y m
    intro u lt
    have le := all u lt
    cases h : p.has u <;> simp [hits,List.filter,h] at le ⊢ <;> omega

theorem noRepeats (xs : List Portion) : disjoint face xs = true ↔ excess face xs = 0 := by
  rw [disjoint_iff,once_iff]
  have sum := gross_eq face xs
  omega

end Obligations.Audit.JournalIntervals
