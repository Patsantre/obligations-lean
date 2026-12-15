import Audit.BookJointChoiceSolver
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable [DecidableEq E]

def record : Content E → Report E (fun _ => Prop)
  | .perform e => fun u => if u = e then some True else none
  | .refrain e => fun u => if u = e then some False else none

theorem records (seen : E → Prop) (x : Content E) :
    extendsReport seen (record x) ↔ Content.Respected seen x := by
  cases x with
  | perform e =>
    constructor
    · intro h
      change seen e
      exact (h e True (by simp [record])).symm ▸ trivial
    intro h k v hit
    by_cases id : k = e
    · subst k
      simp [record] at hit
      exact propext ⟨fun _ => hit,fun _ => h⟩
    simp [record,id] at hit
  | refrain e =>
    constructor
    · intro h
      change ¬ seen e
      rw [h e False (by simp [record])]
      simp
    intro h k v hit
    by_cases id : k = e
    · subst k
      simp [record] at hit
      exact propext ⟨fun a => (h a).elim,fun b => (hit b).elim⟩
    simp [record,id] at hit

def tests (row : List (Content E)) :
    FiniteCharacter.Tests (fun seen : Outcome E (fun _ => Prop) => covers seen row) := by
  apply FiniteCharacter.single _ (row.map record)
  intro seen
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,(records _ _).mpr h⟩
  rintro ⟨r,m,h⟩
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨x,mem,(records _ _).mp h⟩

theorem finite (rows : J → List (Content E)) :
    (∃ seen, ∀ j, covers seen (rows j)) ↔ ∀ js : List J, solve (js.map rows) ≠ [] := by
  rw [FiniteCharacter.compact (fun j seen => covers seen (rows j)) (fun j => tests (rows j))]
  simp [FiniteCharacter.finiteCases,successful]

end Obligations.Audit.BookJointChoice
