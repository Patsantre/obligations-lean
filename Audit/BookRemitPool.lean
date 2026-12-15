import Audit.BookRemitStep
namespace Obligations.Audit.BookRemit
open ClaimTransfer
variable {K P : Type}
open Bargain

variable (r : CollectionRule)
def bound (f : AtOld → Nat) : List AtOld → Nat
  | [] => 0
  | l::ls => l.owed r (f l) + bound f ls

inductive Feasible : List AtOld → Nat → Prop
  | empty : Feasible [] 0
  | cons {l : AtOld} {ls : List AtOld} {n x : Nat} :
      n ≤ l.possibleAssigned → Feasible ls x → Feasible (l::ls) (l.owed r n + x)

theorem exact (ls : List AtOld) (z : Nat) :
    Feasible r ls z ↔ bound r (fun _ => 0) ls ≤ z ∧ z ≤ bound r AtOld.possibleAssigned ls := by
  induction ls generalizing z with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    intro h
    simp [bound] at h
    subst z; exact .empty
  | cons l ls ih =>
    rw [bound,bound]
    constructor
    · intro h
      cases h with
      | @cons _ _ n x a b =>
        have := (ih x).mp b
        have := (interval l r l.possibleAssigned (l.owed r n)).mp ⟨n,a,rfl⟩
        omega
    intro h
    let x := max (l.owed r 0) (z - bound r AtOld.possibleAssigned ls)
    have u := (interval l r l.possibleAssigned (l.owed r 0)).mp ⟨0,Nat.zero_le _,rfl⟩
    have low : bound r (fun _ => 0) ls ≤ bound r AtOld.possibleAssigned ls := by
      clear ih h x
      induction ls with
      | nil => exact Nat.le_refl _
      | cons y ys k =>
        have := (interval y r y.possibleAssigned (y.owed r 0)).mp ⟨0,Nat.zero_le _,rfl⟩
        rw [bound,bound]; omega
    obtain ⟨n,m,e⟩ := (interval l r l.possibleAssigned x).mpr (by omega)
    have hx := (ih (z-x)).mpr (by omega)
    have e' : l.owed r n + (z-x) = z := by omega
    rw [← e']
    exact .cons m hx

end Obligations.Audit.BookRemit
