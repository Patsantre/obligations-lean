import Audit.JointComposition
import Obligations.ReciprocalPerformance
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (j : Journal) (side : Side)

def addAt (side : Side) (day acc : Nat) (r : Receipt) :=
  if r.side = side ∧ r.day ≤ day then acc + r.qty else acc

theorem grows {a b : Nat} (le : a ≤ b) :
    supplied s j side a ≤ supplied s j side b := by
  have bound (xs : Journal) (x y : Nat) (e : x ≤ y) :
      xs.foldl (addAt side a) x ≤ xs.foldl (addAt side b) y := by
    induction xs generalizing x y with
    | nil => exact e
    | cons r _ ih =>
      apply ih
      unfold addAt
      split <;> split <;> first | omega | (simp_all; omega)
  have e := bound j 0 0 (Nat.le_refl _)
  change min (s.total side) (j.foldl (addAt side a) 0) ≤ min (s.total side) (j.foldl (addAt side b) 0)
  omega

theorem reached {a b : Nat} (le : a ≤ b)
    (h : supplied s j side a = s.total side) : supplied s j side b = s.total side := by
  have g := grows s j side le
  exact Nat.le_antisymm (Nat.min_le_left ..) (h ▸ g)

private theorem before (k : Nat) (absent : ∀ r ∈ j, r.side = side → r.day ≠ k) :
    j.foldl (addAt side k) 0 = if k = 0 then 0 else j.foldl (addAt side (k-1)) 0 := by
  have go (xs : Journal) (h : ∀ r ∈ xs, r.side = side → r.day ≠ k) (v : Nat) :
      xs.foldl (addAt side k) v = if k = 0 then v else xs.foldl (addAt side (k-1)) v := by
    induction xs generalizing v with
    | nil => simp
    | cons r rs ih =>
      rw [List.forall_mem_cons] at h
      rw [List.foldl_cons,ih h.2,List.foldl_cons]
      unfold addAt
      by_cases who : r.side = side
      · have diff := h.1 who
        simp only [who,true_and]
        repeat' split
        all_goals omega
      simp [who]
  exact go j absent 0

theorem supporting_receipt (k : Nat) (full : supplied s j side k = s.total side) :
    ∃ r ∈ j, r.side = side ∧ r.day ≤ k ∧ supplied s j side r.day = s.total side := by
  have pos : 0 < s.total side := by
    cases side
    · exact s.positiveCount
    · exact Nat.mul_pos s.positiveCount s.positivePrice
  induction k with
  | zero =>
    by_cases h : ∃ r ∈ j, r.side = side ∧ r.day = 0
    · obtain ⟨r,m,w,d⟩ := h
      exact ⟨r,m,w,by omega,d.symm ▸ full⟩
    have e := before j side 0 (fun r m w d => h ⟨r,m,w,d⟩)
    change min _ (j.foldl (addAt side 0) 0) = _ at full
    rw [e] at full
    simp at full
    omega
  | succ k ih =>
    by_cases h : ∃ r ∈ j, r.side = side ∧ r.day = k+1
    · obtain ⟨r,m,w,d⟩ := h
      exact ⟨r,m,w,by omega,by rw [d]; exact full⟩
    have e := before j side (k+1) (fun r m w d => h ⟨r,m,w,d⟩)
    change min _ (j.foldl (addAt side (k+1)) 0) = _ at full
    rw [e,if_neg (Nat.succ_ne_zero _)] at full
    obtain ⟨r,m,w,d,f⟩ := ih full
    exact ⟨r,m,w,by omega,f⟩

end Obligations.Audit.BookClock
