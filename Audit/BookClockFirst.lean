import Audit.BookClockJournal
import Obligations.ReciprocalPerformance
namespace Obligations.Audit.BookClock
open Consistency Composition

open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (j : Journal) (side : Side)

def byCut (k : Nat) (x : Option Nat) := ∃ n, x = some n ∧ n ≤ k

variable (day : Nat)
def pick (acc : Option Nat) (r : Receipt) :=
  if r.side = side ∧ r.day ≤ day ∧ supplied s j side r.day = s.total side
  then some (acc.elim r.day (min r.day)) else acc

theorem fold_exact (xs : Journal) (acc : Option Nat) (k : Nat) :
    byCut k (xs.foldl (pick s j side day) acc) ↔ byCut k acc ∨
      ∃ r ∈ xs, r.side = side ∧ r.day ≤ day ∧ supplied s j side r.day = s.total side ∧ r.day ≤ k := by
  induction xs generalizing acc with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← or_assoc]
    apply or_congr_left
    unfold pick
    split
    · rename_i h
      cases acc <;> simp [byCut,h.1,h.2.1,h.2.2] <;> omega
    · rename_i h
      exact ⟨Or.inl,fun e => e.resolve_right (fun g => h ⟨g.1,g.2.1,g.2.2.1⟩)⟩

theorem cut_exact (k : Nat) :
    byCut k (fullDay s j side day) ↔ supplied s j side (min day k) = s.total side := by
  rw [show fullDay s j side day = j.foldl (pick s j side day) none from rfl,fold_exact]
  constructor
  · rintro (⟨_,bad,_⟩|⟨r,_,_,a,f,b⟩)
    · contradiction
    exact reached s j side (by omega : r.day ≤ min day k) f
  intro f
  obtain ⟨r,m,w,d,e⟩ := supporting_receipt s j side _ f
  exact Or.inr ⟨r,m,w,by omega,e,by omega⟩

theorem first_exact (n : Nat) :
    fullDay s j side day = some n ↔ n ≤ day ∧ supplied s j side n = s.total side ∧
      ∀ k, k < n → supplied s j side k ≠ s.total side := by
  constructor
  · intro eq
    have e := (cut_exact s j side day n).mp ⟨n,eq,Nat.le_refl _⟩
    have le : n ≤ day := by
      by_cases h : n ≤ day
      · exact h
      rw [Nat.min_eq_left (by omega : day ≤ n)] at e
      obtain ⟨u,b,c⟩ := (cut_exact s j side day day).mpr (by simpa using e)
      rw [eq] at b
      cases b
      exact c
    rw [Nat.min_eq_right le] at e
    refine ⟨le,e,fun k lt f => ?_⟩
    obtain ⟨u,b,c⟩ := (cut_exact s j side day k).mpr (by rwa [Nat.min_eq_right (by omega : k ≤ day)])
    rw [eq] at b
    cases b
    omega
  rintro ⟨le,e,early⟩
  obtain ⟨u,b,c⟩ := (cut_exact s j side day n).mpr (by rwa [Nat.min_eq_right le])
  have f := (cut_exact s j side day u).mp ⟨u,b,Nat.le_refl _⟩
  rw [Nat.min_eq_right (Nat.le_trans c le)] at f
  exact (show u = n from Nat.le_antisymm c (Nat.le_of_not_gt (fun lt => early u lt f))) ▸ b

end Obligations.Audit.BookClock
