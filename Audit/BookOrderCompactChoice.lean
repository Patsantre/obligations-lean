import Audit.BookOrderCompactMaximal
namespace Obligations.Audit.FiniteConsistency

variable {W Q A : Type}
def holds (w : W) (ls : List (W → Prop)) := ∀ p ∈ ls, p w
def permits (rule : Q → W → Prop) (ls : List (W → Prop)) :=
  ∀ qs : List Q, ∃ w, holds w ls ∧ ∀ q ∈ qs, rule q w

open scoped Classical
theorem splitMem {T : Type} {x : T} (ls rs : List T) (h : x ∈ ls ++ rs) : x ∈ ls ∨ x ∈ rs := by
  induction ls with
  | nil => exact .inr h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl (.head _)
    exact (ih e).imp_left (fun k => .tail _ k)

theorem finitePick (rule : Q → W → Prop) (a : Family (W → Prop))
    (ok : valid (permits rule) a) (maximality : ∀ p, valid (permits rule) (extend a p) → a p)
    (view : W → A) (options : List A) (range : ∀ w, view w ∈ options) :
    ∃ x ∈ options, a (fun w => view w = x) := by
  apply Classical.byContradiction
  intro no
  have blocks (xs : List A) (sub : ∀ x ∈ xs, x ∈ options) :
      ∃ ls, ∃ qs : List Q, Within ls a ∧ ∀ w, holds w ls → (∀ q ∈ qs, rule q w) → view w ∉ xs := by
    induction xs with
    | nil => exact ⟨[],[],by simp [Within],by simp⟩
    | cons x xs ih =>
      obtain ⟨ls,qs,k,b⟩ := ih (fun y m => sub y (.tail _ m))
      let p := fun w => view w = x
      have fail : ¬ valid (permits rule) (extend a p) :=
        fun e => no ⟨x,sub _ (.head _),maximality p e⟩
      apply Classical.byContradiction
      intro bad
      apply fail
      intro rs bound ts
      let extra := rs.filter fun r => decide (a r)
      have good : Within (ls ++ extra) a := by
        intro r m
        rcases splitMem ls extra m with n|n
        · exact k _ n
        exact of_decide_eq_true (List.mem_filter.mp n).2
      apply Classical.byContradiction
      intro reject
      apply bad
      refine ⟨ls ++ extra,qs ++ ts,good,?_⟩
      intro w h checks m
      rcases List.mem_cons.mp m with e|e
      · apply reject
        refine ⟨w,?_,fun q n => checks q (List.mem_append_of_mem_right _ n)⟩
        intro r n
        rcases bound r n with rfl|u
        · exact e
        exact h r (List.mem_append_of_mem_right _ (List.mem_filter.mpr ⟨n,decide_eq_true u⟩))
      exact b w (fun r n => h r (List.mem_append_of_mem_left _ n))
        (fun q n => checks q (List.mem_append_of_mem_left _ n)) e
  obtain ⟨ls,qs,m,bad⟩ := blocks options (fun _ m => m)
  obtain ⟨w,h,k⟩ := ok ls m qs
  exact bad w h k (range w)

end Obligations.Audit.FiniteConsistency
