import Audit.BookPromiseObservations
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

variable (r : Feed K)

theorem unique (os : List (Observation K)) (n : Nat) :
    (fits r os n ∧ ∀ x, fits r os x → x = n) ↔
      n < bound r os ∧ n ∈ solutions r os ∧ ∀ x ∈ solutions r os, x = n := by
  constructor
  · rintro ⟨h,u⟩
    have lt : n < bound r os := by
      by_cases e : n < bound r os
      · exact e
      have g := (tail_iff r os n (by omega)).mp h
      have a := u (n+1) ((tail_iff r os (n+1) (by omega)).mpr g)
      omega
    exact ⟨lt,(member r os n).mpr ⟨by omega,h⟩,
      fun x m => u x ((member r os x).mp m).2⟩
  rintro ⟨lt,h,u⟩
  refine ⟨((member r os n).mp h).2,?_⟩
  intro x hx
  have := u _ ((exact r os x).mp hx)
  omega

def certain (q : Quantity K) (day expected : Nat) :=
  (through (weight r day q + expected + 1)).all fun x => value r day x q == expected

theorem determined (q : Quantity K) (day expected : Nat) :
    certain r q day expected = true ↔ ∀ x, q.eval (fill r x) day = some expected := by
  simp only [certain,List.all_eq_true,contains,beq_iff_eq]
  constructor
  · intro test x
    let o : Observation K := ⟨q,day,expected⟩
    suffices fits r [o] x from this o (by simp)
    rw [exact,member]
    refine ⟨Nat.min_le_right _ _,?_⟩
    intro k m
    have e : k = o := by simpa using m
    subst k
    rw [evaluates]
    exact congrArg some (test _ (by simp [bound,o]; omega))
  intro h x _
  have := h x
  rwa [evaluates,Option.some.injEq] at this

theorem sound (q : Quantity K) (d expected : Nat) (h : q.eval r d = some expected) :
    certain r q d expected = true := by
  rw [determined]
  intro x
  rw [← h]
  apply IndependentGuaranteeConsistency.quantity_agrees
  intro k m
  have t := (IndependentGuaranteeConsistency.quantity_known q d r).mp (by simp [h]) k m
  cases e : r k d <;> simp [fill,e] at t ⊢

end Obligations.Audit.BookPromise
