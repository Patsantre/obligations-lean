import Audit.BookBasisSearch
import Audit.BookCoherenceCompact
namespace Obligations.Audit.BookEliminate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {A : Type} (rel : A → A → Bool)

def possible (rs : List (List A)) :=
  ∃ P : A → Prop, (∀ r ∈ rs, ∃ x ∈ r, P x) ∧
    (∀ x, P x → ∃ r ∈ rs, x ∈ r) ∧ ∀ x, P x → ∀ y, P y → rel x y = true

def prune (r : List A) (rs : List (List A)) :=
  rs.map (fun s => s.filter (fun y => r.any (fun x => rel x y)))

def guard (r : List A) (rs : List (List A)) :=
  rs.any fun s => s.all fun y => !(r.any (fun x => rel x y)) ||
    r.any (fun x => rs.all (fun t => t.all (fun z => !(rel y z) || rel x z)))

theorem guard_exact (r : List A) (rs : List (List A)) :
    guard rel r rs = true ↔ ∃ s ∈ rs, ∀ y ∈ s, (∃ x ∈ r, rel x y = true) →
      ∃ x ∈ r, ∀ t ∈ rs, ∀ z ∈ t, rel y z = true → rel x z = true := by
  have rule (x y : Bool) : ((!x || y) = true) ↔ (x = true → y = true) := by
    cases x <;> cases y <;> decide
  simp only [guard,List.any_eq_true,List.all_eq_true,rule]

theorem prune_exact (r : List A) (rs : List (List A)) :
    possible rel (prune rel r rs) ↔ ∃ P : A → Prop,
      (∀ s ∈ rs, ∃ y ∈ s, P y) ∧
      (∀ y, P y → (∃ s ∈ rs, y ∈ s) ∧ ∃ x ∈ r, rel x y = true) ∧
      ∀ x, P x → ∀ y, P y → rel x y = true := by
  constructor
  · rintro ⟨P,c,m,h⟩
    refine ⟨P,?_,?_,h⟩
    · intro s u
      obtain ⟨y,a,b⟩ := c _ (List.mem_map.mpr ⟨s,u,rfl⟩)
      exact ⟨y,(List.mem_filter.mp a).1,b⟩
    intro y a
    obtain ⟨t,b,g⟩ := m y a
    obtain ⟨s,u,rfl⟩ := List.mem_map.mp b
    obtain ⟨v,w⟩ := List.mem_filter.mp g
    exact ⟨⟨s,u,v⟩,List.any_eq_true.mp w⟩
  rintro ⟨P,c,m,h⟩
  refine ⟨P,?_,?_,h⟩
  · intro t u
    obtain ⟨s,a,rfl⟩ := List.mem_map.mp u
    obtain ⟨y,v,w⟩ := c s a
    exact ⟨y,List.mem_filter.mpr ⟨v,List.any_eq_true.mpr (m y w).2⟩,w⟩
  intro y a
  obtain ⟨⟨s,u,v⟩,g⟩ := m y a
  exact ⟨_,List.mem_map.mpr ⟨s,u,rfl⟩,List.mem_filter.mpr ⟨v,List.any_eq_true.mpr g⟩⟩

end Obligations.Audit.BookEliminate
