import Audit.BookCapLocal
namespace Obligations.Audit.BookCap
open IndependentGuarantee IndependentGuarantee.GuarantorLiability
variable {K P : Type}

def clears (room : Nat) (xs : List Allocation) :=
  ∀ x ∈ xs, applyLimit (gross x.claim) (some (room - (total xs - x.amount)))
    .absenceOfIntentProved = .ok x.amount

theorem member_le (xs : List Allocation) (x : Allocation) (h : x ∈ xs) :
    x.amount ≤ total xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp h with e|m
    · subst x; omega
    have := ih m
    omega

theorem individual (room : Nat) (xs : List Allocation) :
    clears room xs ↔
      ∀ x ∈ xs, min (gross x.claim) (room - (total xs - x.amount)) = x.amount := by
  simp only [clears,limited,Except.ok.injEq]

theorem budget (room : Nat) (xs : List Allocation) (h : clears room xs) :
    total xs ≤ room := by
  rw [individual] at h
  by_cases lim : total xs ≤ room
  · exact lim
  have zero : ∀ x ∈ xs, x.amount = 0 := by
    intro x m
    have := h x m
    omega
  suffices total xs = 0 by omega
  clear h lim
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [total,zero y (by simp),ih (fun x m => zero x (by simp [m]))]

theorem joint (room : Nat) (xs : List Allocation) :
    clears room xs ↔ capped xs ∧ total xs = min room (demand (xs.map Allocation.claim)) := by
  constructor
  · intro h
    have u := budget room xs h
    rw [individual] at h
    have c : capped xs := by
      intro x m
      have := h x m
      omega
    refine ⟨c,?_⟩
    have l := total_le xs c
    by_cases tight : total xs = room
    · omega
    have f : full xs := by
      intro x m
      have a := h x m
      have b := member_le xs x m
      omega
    have := (saturated xs c).mpr f
    omega
  rintro ⟨c,z⟩
  rw [individual]
  intro x m
  have a := c x m
  have b := member_le xs x m
  by_cases tight : total xs = room
  · omega
  have := (saturated xs c).mp (by omega) x m
  omega

end Obligations.Audit.BookCap
