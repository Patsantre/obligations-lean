import Audit.BookAnswersScope
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V) (b : Assessment H Unit) (r : Profile)

abbrev Ledger := (s : Slot refs) → Raw refs p s → Prop

def realized (z : Ledger refs p) :=
  ∀ s, used refs (data refs p) (assess b r) s →
    ∃ x, Witness (localAt refs (data refs p) s).model (inputs refs (data refs p) (assess b r) s) x ∧
      z s = view refs p b r s x

def admissible :=
  ∀ i, p.active i b = true →
    (localAt refs (data refs p) (index refs i)).model.admissible
      (inputs refs (data refs p) (assess b r) (index refs i))

theorem all_sources (ok : admissible refs p b r) : ∃ z, realized refs p b r z := by
  letI := Classical.propDecidable
  have one (s) (h : used refs (data refs p) (assess b r) s) :
      ∃ x, Witness (localAt refs (data refs p) s).model (inputs refs (data refs p) (assess b r) s) x := by
    obtain ⟨i,rfl,on⟩ := h
    exact (localAt refs (data refs p) _).registered.realizable (entry _).proved _ (ok i on)
  refine ⟨fun s => if h : used refs (data refs p) (assess b r) s then
    view refs p b r s (one s h).choose else fun _ => False,?_⟩
  exact fun s h => ⟨_,(one s h).choose_spec,dif_pos h⟩

def links (z : Ledger refs p) (o : Outcome K V) :=
  ∀ i, p.active i b = true → ∀ x, z (index refs i) x →
    Witness (localAt refs (data refs p) (index refs i)).model
      (inputs refs (data refs p) (assess b r) (index refs i)) x →
    extendsReport o (p.write i x)

def join (z : Ledger refs p) (o : Outcome K V) : Sheet refs p
  | .inl k => o k
  | .inr s => z s

theorem joined (ok : validAt refs p b r) (z : Ledger refs p) (o : Outcome K V) :
    atInput refs p b r (join refs p z o) ↔ realized refs p b r z ∧ links refs p b r z o := by
  constructor
  · intro all
    constructor
    · intro s h
      obtain ⟨x,hx⟩ := all s h
      obtain ⟨⟨w,_⟩,eq⟩ := (read refs p b r _ s h x).mp hx
      exact ⟨x,w,eq⟩
    intro i on y member wy
    have h : used refs (data refs p) (assess b r) (index refs i) := ⟨i,rfl,on⟩
    obtain ⟨x,hx⟩ := all _ h
    obtain ⟨⟨wx,fit⟩,eq⟩ := (read refs p b r _ _ h x).mp hx
    change z (index refs i) = _ at eq
    rw [eq] at member
    have e : p.write i x = p.write i y := (ok i on).2 x y wx wy member
    rw [← e]
    exact fit i rfl on
  rintro ⟨all,fit⟩ s h
  obtain ⟨x,w,eq⟩ := all s h
  refine ⟨x,(read refs p b r _ s h x).mpr ⟨⟨w,?_⟩,eq⟩⟩
  rintro i rfl on
  exact fit i on x (by rw [eq]; exact self ..) w

end Obligations.Audit.BookAnswers
