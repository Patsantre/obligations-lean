import Audit.BookPropagationMerge
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E)
  (t : BookColumns.Table refs H K V) (b : Assessment H Unit) (r : Profile)
local notation "D" => BookColumns.book refs t
local notation "A" => assess b r
local notation "Valid" => validAt refs (BookColumns.plan refs t) b r

def exactRows (rows : I → List (Report K V)) :=
  ∀ i x, x ∈ rows i ↔
    (t.active i b = true ∧ ∃ y, BookPins.localOK refs D A i y ∧ (D).write i y = x) ∨
    (t.active i b ≠ true ∧ x = fun _ => none)

theorem enumerate (valid : Valid) : ∃ rows, exactRows refs t b r rows := by
  letI := Classical.propDecidable
  have one (i) : ∃ xs : List (Report K V), ∀ x, x ∈ xs ↔
      (t.active i b = true ∧ ∃ y, BookPins.localOK refs D A i y ∧ (D).write i y = x) ∨
      (t.active i b ≠ true ∧ x = fun _ => none) := by
    by_cases on : t.active i b = true
    · let u := row refs D i
      have ok : validUse u A := valid i
      obtain ⟨ys,sound,cover⟩ := finite_witnesses u.number u.args (u.inputs A) (ok on).1
      refine ⟨ys.map u.encode,?_⟩
      intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨y,h,rfl⟩
        exact .inl ⟨on,y,sound _ h,rfl⟩
      rintro (⟨_,y,w,rfl⟩ | ⟨bad,_⟩)
      · obtain ⟨z,h,eq⟩ := cover y w
        exact ⟨z,h,((ok on).2 y z w (sound _ h) eq).symm⟩
      exact False.elim (bad on)
    exact ⟨[fun _ => none],fun x => by simp [on]⟩
  exact ⟨fun i => Classical.choose (one i),fun i => Classical.choose_spec (one i)⟩

variable (rows : I → List (Report K V))
theorem local_exact (h : exactRows refs t b r rows) (i : I) (o : Outcome K V) :
    fits rows i o ↔ BookColumns.accepts refs t b r o i := by
  constructor
  · rintro ⟨x,hit,ext⟩ on
    rcases (h _ _).mp hit with ⟨_,y,ok,rfl⟩ | ⟨bad,_⟩
    · exact ⟨y,ok,ext⟩
    exact False.elim (bad on)
  intro run
  by_cases on : t.active i b = true
  · obtain ⟨y,w,e⟩ := run on
    exact ⟨_,(h _ _).mpr (.inl ⟨on,y,w,rfl⟩),e⟩
  exact ⟨_,(h _ _).mpr (.inr ⟨on,rfl⟩),by intro k v bad; cases bad⟩

theorem single (valid : Valid) (h : exactRows refs t b r rows) (i : I)
    (fixedRow : ¬ BookPins.variableRow refs i) (x y : Report K V)
    (hx : x ∈ rows i) (hy : y ∈ rows i) : x = y := by
  rcases (h i _).mp hx with ⟨on,u,hu,rfl⟩ | ⟨off,rfl⟩ <;>
    rcases (h i _).mp hy with ⟨yes,v,hv,rfl⟩ | ⟨no,rfl⟩
  · have f : fixed (number refs (index refs i)) = true := by
      cases eq : fixed (number refs (index refs i))
      · exact False.elim (fixedRow eq)
      rfl
    exact (valid i on).2 u v hu hv (fixed_same _ f _ _ _ _ (valid i on).1 hu hv)
  · exact False.elim (no on)
  · exact False.elim (off yes)
  rfl

end Obligations.Audit.BookPropagation
