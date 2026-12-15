import Audit.BookImputeChoice
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

def total : List Nat → Nat
  | [] => 0
  | n::xs => n + total xs

def scaled (den used : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | x::xs, y::ys => y ≤ x ∧ y*den = used*x ∧ scaled den used xs ys
  | _, _ => False

def fits (den used : Nat) (xs : List Nat) := ∀ n ∈ xs, den ∣ used*n

def divide (den used : Nat) (xs : List Nat) := xs.map (fun x => used*x/den)

theorem exact_shares (xs ys : List Nat) (den used : Nat)
    (room : used ≤ den) (cap : total xs ≤ den) :
    scaled den used xs ys ↔ fits den used xs ∧ ys = divide den used xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [scaled,fits,divide]
  | cons x xs ih =>
    simp only [total] at cap
    cases ys with
    | nil => simp [scaled,divide]
    | cons y ys =>
      have tail := ih ys (by omega)
      have crit : y ≤ x ∧ y*den = used*x ↔ den ∣ used*x ∧ y = used*x/den := by
        by_cases pos : 0 < den
        · constructor
          · rintro ⟨_,h⟩
            rw [← h]
            exact ⟨Nat.dvd_mul_left ..,(Nat.mul_div_cancel _ pos).symm⟩
          rintro ⟨d,rfl⟩
          have eq := Nat.div_mul_cancel d
          refine ⟨Nat.le_of_mul_le_mul_left ?_ pos,eq⟩
          rw [Nat.mul_comm,eq]
          exact Nat.mul_le_mul_right x room
        have h : den = 0 := by omega
        have z : x = 0 := by omega
        simp [h,z]
      simp only [scaled,← and_assoc,crit]
      simp only [fits,List.mem_cons,divide,List.map,List.cons.injEq] at tail ⊢
      rw [tail]
      simp [and_assoc,and_left_comm,and_comm]

theorem balance (xs ys : List Nat) (den used : Nat) (h : scaled den used xs ys) :
    total ys * den = used * total xs ∧ total ys ≤ total xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [total,scaled]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨a,b,t⟩ := h
      obtain ⟨e,l⟩ := ih ys t
      exact ⟨by rw [total,total,Nat.add_mul,b,e,Nat.mul_add], Nat.add_le_add a l⟩

theorem conservation (xs ys : List Nat) (paid : Nat)
    (h : scaled (total xs) (min paid (total xs)) xs ys) :
    total ys = min paid (total xs) := by
  obtain ⟨e,l⟩ := balance _ _ _ _ h
  by_cases pos : 0 < total xs
  · exact Nat.eq_of_mul_eq_mul_right pos e
  omega

end Obligations.Audit.BookImpute
