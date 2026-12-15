import Audit.BookBandsCoverage
namespace Obligations.Audit.BookBands
open Surety.Deadline

variable {α : Type}

theorem concat_mem (x : α) (l r : List α) : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,or_assoc]

theorem kept (x : α) (p : α → Bool) (l : List α) :
    x ∈ l.filter p ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : p b = true
    · by_cases eq : x = b
      · simp [eq,h]
      simp [h,eq,ih]
    by_cases eq : x = b
    · subst x; simp [h,ih]
    simp [h,eq,ih]

theorem mapped {β : Type} (x : β) (f : α → β) (l : List α) :
    x ∈ l.map f ↔ ∃ a ∈ l, f a = x := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih,or_and_right,exists_or,eq_comm]

def selections : List α → List (List α)
  | [] => [[]]
  | x::xs => selections xs ++ (selections xs).map (List.cons x)

theorem selected {ys xs : List α} (h : ys ∈ selections xs) : ∀ a ∈ ys, a ∈ xs := by
  induction xs generalizing ys with
  | nil => simp [selections] at h; simp [h]
  | cons x xs ih =>
    simp only [selections,concat_mem,mapped] at h
    rcases h with m | ⟨zs,mem,rfl⟩
    · exact fun a e => List.mem_cons_of_mem _ (ih m a e)
    intro a e
    exact List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (ih mem a))

def cost (w : α → Nat) : List α → Nat
  | [] => 0
  | a::xs => w a + cost w xs

open Classical in
theorem extract (w : α → Nat) (x : α) (ys : List α) (h : x ∈ ys) :
    ∃ zs, (∀ a, a ∈ zs ↔ a ∈ ys ∧ a ≠ x) ∧ w x + cost w zs ≤ cost w ys := by
  letI : DecidableEq α := Classical.typeDecidableEq α
  let rest (l : List α) := l.filter (fun a => decide (a ≠ x))
  refine ⟨rest ys,by simp [rest,kept],?_⟩
  have le (l : List α) : cost w (rest l) ≤ cost w l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons b l ih =>
      by_cases e : b = x
      · simp [rest,e,cost] at *; omega
      simp [rest,e,cost] at *; omega
  induction ys with
  | nil => simp at h
  | cons b ys ih =>
    by_cases e : b = x
    · subst b
      simpa [rest,cost] using Nat.add_le_add_left (le ys) (w x)
    have v := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
    simp [rest,e,cost] at v ⊢
    omega

theorem finite_support (w : α → Nat) (xs ys : List α) (sub : ∀ a ∈ ys, a ∈ xs) :
    ∃ zs ∈ selections xs, (∀ a, a ∈ zs ↔ a ∈ ys) ∧ cost w zs ≤ cost w ys := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨[],by simp [selections],?_,Nat.zero_le _⟩
    intro a
    exact ⟨fun h => False.elim (by simp at h),sub a⟩
  | cons x xs ih =>
    by_cases e : x ∈ ys
    · obtain ⟨rs,mem,le⟩ := extract w x ys e
      obtain ⟨zs,p,q,r⟩ := ih rs fun a h =>
        (List.mem_cons.mp (sub a ((mem a).mp h).1)).resolve_left ((mem a).mp h).2
      refine ⟨x::zs,?_,?_,Nat.le_trans (Nat.add_le_add_left r _) le⟩
      · simp [selections,p,concat_mem,mapped]
      intro a
      by_cases eq : a = x
      · simp [eq,e]
      simp [q,mem,eq]
    obtain ⟨zs,p,q,r⟩ := ih ys fun a h =>
      (List.mem_cons.mp (sub a h)).resolve_left (fun eq => e (eq ▸ h))
    exact ⟨zs,by simp [selections,p,concat_mem,mapped],q,r⟩

end Obligations.Audit.BookBands
