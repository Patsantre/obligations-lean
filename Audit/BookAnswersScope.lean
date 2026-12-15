import Audit.BookAnswersJoint
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V) (b : Assessment H Unit) (r : Profile)

def atInput := common refs (data refs (recording refs p b r)) (assess b r)

theorem unique (ok : validAt refs p b r) (z z' : Sheet refs p)
    (w : atInput refs p b r z) (w' : atInput refs p b r z')
    (i : I) (on : p.active i b = true) (fix : ¬ BookPins.variableRow refs i) :
    z (.inr (index refs i)) = z' (.inr (index refs i)) := by
  let s := index refs i
  have used₁ : used refs (data refs p) (assess b r) s := ⟨i,rfl,on⟩
  obtain ⟨x,hx⟩ := w s used₁
  obtain ⟨y,hy⟩ := w' s used₁
  obtain ⟨⟨wx,_⟩,ex⟩ := (read refs p b r z s used₁ x).mp hx
  obtain ⟨⟨wy,_⟩,ey⟩ := (read refs p b r z' s used₁ y).mp hy
  have det : fixed (number refs s) = true := by
    cases t : fixed (number refs s)
    · exact (fix t).elim
    · rfl
  exact ex.trans (((faithful refs p b r s x y).mpr
    (fixed_same _ det _ _ _ _ (ok i on).1 wx wy)).trans ey.symm)

theorem complete (scope : Assessment H Unit → Prop) :
    works refs p scope r ↔ ∀ t, scope t →
      validAt refs (recording refs p t r) t r ∧ ∃ z, atInput refs p t r z := by
  constructor
  · rintro ⟨ok,all⟩ t h
    obtain ⟨out,w⟩ := all (assess t r) ⟨h,rfl⟩
    obtain ⟨z,_,v⟩ := (preserve refs p t r out.1).mp (extract refs _ _ _ out w)
    exact ⟨(valid ..).mpr (ok t h),z,v⟩
  intro test
  refine ⟨fun t h => (valid ..).mp (test t h).1,?_⟩
  rintro ⟨history,cut,known,reading⟩ ⟨h,e⟩
  change reading = r at e
  subst reading
  let t : Assessment H Unit := ⟨history,cut,known,()⟩
  obtain ⟨_,z,v⟩ := test t h
  have c := (preserve refs p t r _).mpr ⟨z,rfl,v⟩
  obtain ⟨rows,w⟩ := (RegistryIdentity.exact refs (data refs p) (domain scope r) _ _).mpr c
  exact ⟨(_,rows),w⟩

theorem all105 {J : Type} (addresses : Paragraph → J → Address C E)
    (plan : Plan (refsAt addresses) H K V) (scope : Assessment H Unit → Prop) :
    (∀ t, scope t → ∀ js ks, completeTest addresses plan sarbash t js ks) ↔
      ∀ t, scope t → validAt _ (recording _ plan t sarbash) t sarbash ∧
        ∃ z, atInput _ plan t sarbash z := by
  rw [← all_paragraphs,complete]

end Obligations.Audit.BookAnswers
