import Audit.BookPortionRatio
namespace Obligations.Audit.BookPortion
open ClaimTransfer

theorem reconstruct (a x : Row) (n d : Nat) (pos : 0 < a.balance)
    (u : fits (.fraction n d) a) (v : fits (.fraction n d) x) :
    fits (.fraction a.assigned a.balance) x := by
  obtain ⟨h,b,e⟩ := (fraction ..).mp u
  have q := ((fraction ..).mp v).2.2
  refine (fraction ..).mpr ⟨pos,?_,?_⟩
  · have le := Nat.mul_le_mul_left a.balance b
    rw [e] at le
    exact Nat.le_of_not_gt (fun z => Nat.not_lt_of_le le (Nat.mul_lt_mul_of_pos_right z h))
  apply Nat.eq_of_mul_eq_mul_right h
  rw [Nat.mul_assoc,← e,Nat.mul_left_comm,q]
  simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def common (xs : List Row) := ∃ n d, ∀ x ∈ xs, fits (.fraction n d) x

def verify (a : Row) (xs : List Row) :=
  xs.all fun x => decide (a.assigned ≤ a.balance ∧ x.balance*a.assigned = x.assigned*a.balance)

def check : List Row → Bool
  | [] => true
  | a::xs => if a.balance = 0 then a.assigned == 0 && check xs else verify a (a::xs)

theorem exact (xs : List Row) : check xs = true ↔ common xs := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨0,1,by simp⟩,fun _ => rfl⟩
  | cons a xs ih =>
    rw [check]
    split
    · rename_i h
      rw [Bool.and_eq_true,beq_iff_eq,ih]
      constructor
      · rintro ⟨z,n,d,t⟩
        by_cases empty : xs = []
        · subst xs
          exact ⟨0,1,by simp [fraction,h,z]⟩
        cases xs with
        | nil => contradiction
        | cons y ys =>
          have := ((fraction ..).mp (t y (by simp)))
          exact ⟨n,d,by simp [fraction,h,z,this.1,this.2.1] at t ⊢; exact t⟩
      rintro ⟨n,d,t⟩
      obtain ⟨u,_,e⟩ := (fraction ..).mp (t a (by simp))
      rw [h,Nat.zero_mul] at e
      exact ⟨Nat.eq_of_mul_eq_mul_right u (e.symm.trans (Nat.zero_mul d).symm), n,d,fun x m => t x (by simp [m])⟩
    · rename_i h
      have pos : 0 < a.balance := by omega
      simp only [verify,List.all_eq_true,decide_eq_true_eq]
      constructor
      · exact fun g => ⟨a.assigned,a.balance,fun x m => (fraction ..).mpr ⟨pos,g x m⟩⟩
      rintro ⟨n,d,t⟩ x m
      exact ((fraction ..).mp (reconstruct a x n d pos (t a (by simp)) (t x m))).2

end Obligations.Audit.BookPortion
