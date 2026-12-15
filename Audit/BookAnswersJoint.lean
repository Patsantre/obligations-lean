import Audit.BookAnswers
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V) (b : Assessment H Unit) (r : Profile)

abbrev Sheet := Outcome (K ⊕ Slot refs) (Value refs p)

def forget (o : Sheet refs p) : Outcome K V := fun k => o (.inl k)

theorem line (o : Sheet refs p) (i : I) (x : Raw refs p (index refs i)) :
    extendsReport o ((recording refs p b r).write i x) ↔
      extendsReport (forget refs p o) (p.write i x) ∧
        o (.inr (index refs i)) = view refs p b r _ x := by
  constructor
  · intro h
    exact ⟨fun k => h (.inl k), h (.inr _) _ (by simp [recording])⟩
  rintro ⟨old,new⟩ (k|s) v hit
  · exact old k v hit
  simp only [recording] at hit
  split at hit
  · rename_i e
    subst s
    exact new.trans (Option.some.inj hit)
  · contradiction

theorem read (o : Sheet refs p) (s : Slot refs) (on : used refs (data refs p) (assess b r) s)
    (x : Raw refs p s) :
    explains refs (data refs (recording refs p b r)) (assess b r) o s x ↔
      explains refs (data refs p) (assess b r) (forget refs p o) s x ∧
      o (.inr s) = view refs p b r s x := by
  constructor
  · rintro ⟨w,all⟩
    refine ⟨⟨w,?_⟩,?_⟩
    · rintro i rfl active
      exact ((line refs p b r o i _).mp (all i rfl active)).1
    obtain ⟨i,rfl,active⟩ := on
    exact ((line refs p b r o i _).mp (all i rfl active)).2
  rintro ⟨⟨w,all⟩,eq⟩
  refine ⟨w,?_⟩
  rintro i rfl active
  exact (line refs p b r o i _).mpr ⟨all i rfl active,eq⟩

theorem preserve (o : Outcome K V) :
    common refs (data refs p) (assess b r) o ↔
      ∃ z, forget refs p z = o ∧
        common refs (data refs (recording refs p b r)) (assess b r) z := by
  constructor
  · intro all
    letI := Classical.propDecidable
    let z : Sheet refs p := fun
      | .inl k => o k
      | .inr s => if h : used refs (data refs p) (assess b r) s then
          view refs p b r s (all s h).choose else fun _ => False
    refine ⟨z,rfl,fun s h => ⟨_,(read refs p b r z s h _).mpr ⟨(all s h).choose_spec,?_⟩⟩⟩
    exact dif_pos h
  rintro ⟨z,rfl,all⟩ s h
  obtain ⟨x,w⟩ := all s h
  exact ⟨x,((read refs p b r z s h x).mp w).1⟩

end Obligations.Audit.BookAnswers
