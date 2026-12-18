import B5Scope

namespace B5.Projection
open B5.Scope B5.Evidence

/-- На каждом фиксированном чтении полная история уже содержит дату,
срез доступных данных и сведения по делу. Два ответа на узкий вопрос
сравниваются на одной и той же записи. -/
def cell (j : Nat) (x : Observation) : Option Nat :=
  match x.known.getD j 0 with | 0 => none | v+1 => some v

def observed (xs : List Observation) (j : Nat) :=
  common (xs.map fun x => x.known.getD j 0)

theorem exactly (xs : List Observation) (j value : Nat) :
    observed xs j = value+1 ↔ Answer (· ∈ xs) (cell j) value := by
  rw [observed,common_iff]
  constructor
  · intro h
    have live : ∃ x, x ∈ xs := by
      cases xs with
      | nil => simp at h
      | cons x xs => exact ⟨x,by simp⟩
    refine ⟨live,fun x hx => ?_⟩
    have val := h.2 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simp only [cell,val]
  · rintro ⟨⟨x,h⟩,all⟩
    constructor
    · cases xs <;> simp_all
    · intro m mm
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mm
      specialize all y hy
      unfold cell at all
      cases r : y.known.getD j 0 <;> simp_all

theorem admittedExactly (xs : List Observation) (j value : Nat) (q : Vector) :
    observed ((xs.filter (fun h => covers q h.fields)).filter (·.admitted)) j = value+1 ↔
      Answer (fun x => x ∈ xs ∧ covers q x.fields = true ∧ x.admitted = true) (cell j) value := by
  rw [exactly]
  simp only [Answer, selectedScope]

variable {H A : Type}

/-- Полнота измерений для данного непустого множества продолжений:
известность в каждой точке плюс отсутствие пары с разными ответами.
Нельзя принять два одинаковых none за установленный результат. -/
def CoversQuestion (r : H → Prop) (read : H → Option A) (agree : H → H → Prop) : Prop :=
  (∀ x, r x → ∃ a, read x = some a) ∧
  ∀ x y, r x → r y → agree x y → read x = read y

theorem fiberCriterion (r : H → Prop) (read : H → Option A) (agree : H → H → Prop)
    (refl : ∀ x, agree x x) :
    CoversQuestion r read agree ↔
      ∀ x, r x → ∃ a, Answer (fun y => r y ∧ agree x y) read a := by
  constructor
  · rintro ⟨complete,invariant⟩ x hx
    obtain ⟨a,e⟩ := complete x hx
    exact ⟨a,⟨x,hx,refl x⟩,fun y h => (invariant x y hx h.1 h.2).symm.trans e⟩
  · intro yes
    constructor
    · intro x hx
      obtain ⟨a,h⟩ := yes x hx
      exact ⟨a,h.2 x ⟨hx,refl x⟩⟩
    · intro x y hx hy e
      obtain ⟨_,h⟩ := yes x hx
      exact (h.2 x ⟨hx,refl x⟩).trans (h.2 y ⟨hy,e⟩).symm

theorem irreducibleStop (r : H → Prop) (read : H → Option A)
    (x : H) (live : r x) (no : read x = none) (agree : H → H → Prop) :
    ¬ CoversQuestion r read agree := by
  intro h
  have ⟨_,e⟩ := h.1 x live
  rw [no] at e
  contradiction

theorem keepsAnswer {r : H → Prop} {q : H → Option A} {a : A}
    (known : Answer r q a) {measure : H → Prop} (real : ∃ x, r x ∧ measure x) :
    Answer (fun x => r x ∧ measure x) q a :=
  refinement (fun _ h => h.1) real known

end B5.Projection
