import Audit.BookPriorityFundPool
namespace Obligations.Audit.BookPriorityFund
open ClaimTransfer
variable {K P : Type}
open Statutory

theorem extra (xs : List Line) (h : valid xs) (s : slack xs) (n : Nat) :
    Split xs (total xs + n) := by
  induction xs with
  | nil => simp [slack] at s
  | cons x xs ih =>
    have sub : valid xs := fun y m => h y (by simp [m])
    obtain ⟨y,m,e⟩ := s
    rw [total]
    rcases List.mem_cons.mp m with a|m
    · subst y
      rw [Nat.add_right_comm]
      exact .cons ((single ..).mpr (by omega)) (minimal xs sub)
    rw [Nat.add_assoc]
    exact .cons ((single ..).mpr (Nat.min_eq_left (h x (by simp)))) (ih sub ⟨y,m,e⟩)

def check (xs : List Line) (n : Nat) :=
  xs.all (fun x => decide (x.acquired ≤ x.balance)) && decide (total xs ≤ n) &&
    (n == total xs || xs.any fun x => x.acquired == x.balance)

theorem exact (xs : List Line) (n : Nat) : check xs n = true ↔ Split xs n := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc]
  refine ⟨?_,lower xs n⟩
  rintro ⟨h,l,e|s⟩
  · rw [e]; exact minimal xs h
  have z := extra xs h s (n-total xs)
  rwa [Nat.add_sub_of_le l] at z

theorem remainder (xs : List Line) (n : Nat) :
    (∃ credited, credited ≤ n ∧ Split xs credited) ↔ valid xs ∧ total xs ≤ n := by
  constructor
  · rintro ⟨k,l,m⟩
    have := lower xs k m
    exact ⟨this.1,Nat.le_trans this.2.1 l⟩
  exact fun h => ⟨_,h.2,minimal xs h.1⟩

end Obligations.Audit.BookPriorityFund
