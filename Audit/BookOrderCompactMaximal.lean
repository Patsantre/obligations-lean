import Audit.BookOrderCompactTower
namespace Obligations.Audit.FiniteConsistency

variable {X : Type}
def Within (ls : List X) (a : Family X) := ∀ x ∈ ls, a x
def extend (a : Family X) (x : X) : Family X := fun y => y = x ∨ a y
variable (allows : List X → Prop)
def valid (a : Family X) := ∀ ls, Within ls a → allows ls

open scoped Classical
noncomputable def grow (a : Family X) :=
  if h : ∃ x, ¬a x ∧ valid allows (extend a x) then extend a (Classical.choose h) else a

theorem grows (a : Family X) : Sub a (grow allows a) := by
  unfold grow
  split
  · exact fun _ m => .inr m
  exact fun _ m => m

theorem contains (D : Family (Family X)) (ts : ∀ a, D a → Tower (grow allows) a)
    (ls : List X) (h : Within ls (join D)) : ls = [] ∨ ∃ a, D a ∧ Within ls a := by
  induction ls with
  | nil => exact .inl rfl
  | cons x xs ih =>
    obtain ⟨a,m,n⟩ := h x (.head _)
    right
    rcases ih (fun y k => h y (.tail _ k)) with rfl|⟨b,i,j⟩
    · exact ⟨a,m,by simp [Within,n]⟩
    rcases chain _ (grows allows) (ts a m) (ts b i) with k|k
    · refine ⟨a,m,?_⟩
      intro y p
      rcases List.mem_cons.mp p with rfl|p
      · exact n
      exact k y (j y p)
    refine ⟨b,i,?_⟩
    intro y p
    rcases List.mem_cons.mp p with rfl|p
    · exact k y n
    exact j y p

theorem maximal (base : allows []) :
    ∃ a, valid allows a ∧ ∀ x, valid allows (extend a x) → a x := by
  obtain ⟨a,t,h⟩ := top (grow allows)
  refine ⟨a,?_,?_⟩
  · clear h
    induction t with
    | next _ ih =>
      unfold grow
      split
      · rename_i q
        exact (Classical.choose_spec q).2
      exact ih
    | sup D ts ih =>
      intro ls m
      rcases contains allows D ts ls m with rfl|⟨b,i,j⟩
      · exact base
      exact ih b i ls j
  intro x ok
  apply Classical.byContradiction
  intro n
  have more : ∃ y, ¬a y ∧ valid allows (extend a y) := ⟨x,n,ok⟩
  unfold grow at h
  rw [dif_pos more] at h
  exact (Classical.choose_spec more).1 (h _ (.inl rfl))

end Obligations.Audit.FiniteConsistency
