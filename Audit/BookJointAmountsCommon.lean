import Audit.BookJointChoiceCheck
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (rows : V → J → List (Content E))

def common (vs : List V) :=
  ∃ v ∈ vs, ∃ seen, ∀ j, covers seen (rows v j)

def feasible (vs : List V) (js : List J) :=
  ∃ v ∈ vs, viable (rows v) js

theorem finiteFailure (vs : List V) : ¬ common rows vs ↔ ∃ js, ¬ feasible rows vs js := by
  constructor
  · induction vs with
    | nil => exact fun _ => ⟨[],by simp [feasible]⟩
    | cons v vs ih =>
      intro no
      have fail : ¬ ∃ seen, ∀ j, covers seen (rows v j) :=
        fun h => no ⟨v,.head _,h⟩
      obtain ⟨xs,bad,_⟩ := (minimalFailure (rows v)).mp fail
      obtain ⟨ys,dead⟩ := ih (by
        rintro ⟨w,m,h⟩
        exact no ⟨w,.tail _ m,h⟩)
      refine ⟨xs ++ ys,?_⟩
      rintro ⟨w,m,s,h⟩
      rcases List.mem_cons.mp m with rfl|tail
      · exact bad ⟨s,fun j g => h j ((mem_cat ..).mpr (.inl g))⟩
      exact dead ⟨w,tail,s,fun j g => h j ((mem_cat ..).mpr (.inr g))⟩
  rintro ⟨js,bad⟩ ⟨w,m,s,h⟩
  exact bad ⟨w,m,s,fun j _ => h j⟩

def check (vs : List V) (js : List J) : Bool :=
  vs.any (fun v => !(solve (js.map (rows v))).isEmpty)

theorem check_exact (vs : List V) (js : List J) :
    check rows vs js = true ↔ feasible rows vs js := by
  have e (xs : List (List (Content E))) : xs.isEmpty = false ↔ xs ≠ [] := by
    cases xs <;> simp [List.isEmpty]
  simp [check,feasible,viable_iff,List.any_eq_true,e]

theorem uniform (vs : List V) :
    common rows vs ↔ ∀ js, check rows vs js = true := by
  simp only [check_exact]
  constructor
  · rintro ⟨w,m,s,h⟩ js
    exact ⟨w,m,s,fun j _ => h j⟩
  intro ok
  apply Classical.byContradiction
  intro no
  obtain ⟨js,bad⟩ := (finiteFailure rows vs).mp no
  exact bad (ok js)

end Obligations.Audit.BookJointAmounts
