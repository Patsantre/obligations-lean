import Audit.BookCoherence
namespace Obligations.Audit.BookCoherence
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile)
local notation "D" => data refs p
local notation "Col" => IdentityCompact.Column (K := K) refs
local notation "Val" => IdentityCompact.Cell refs (data refs p)

def answers (b : Assessment H Unit) (i : I) (w : World refs p T) :=
  (D).active i (assess b r) = true → ∃ x,
    atHistory refs p tag r b w (.inr (index refs i)) = some x ∧
    Witness (localAt refs D (index refs i)).model
      (inputs refs D (assess b r) (index refs i)) x ∧
    extendsReport (IdentityCompact.global refs D (atHistory refs p tag r b w)) ((D).write i x)

theorem forget (b : Assessment H Unit) (i : I) (w : World refs p T)
    (h : answers refs p tag r b i w) : holds refs p tag r b i w := by
  intro on
  obtain ⟨x,e,ok,ext⟩ := h on
  exact ⟨x,ok,(IdentityCompact.split ..).mpr ⟨ext,fun _ => e⟩⟩

noncomputable def fill (w : World refs p T) : World refs p T := by
  letI := Classical.propDecidable
  rintro ⟨k,t⟩
  cases k with
  | inl k => exact w ⟨.inl k,t⟩
  | inr s =>
    exact if fixed (number refs s) then
      if g : (localAt refs D s).model.admissible t then
        some ((localAt refs D s).registered.realizable (entry (number refs s)).proved t g).choose
      else none
    else w ⟨.inr s,t⟩

theorem restore (b : Assessment H Unit) (ok : validAt refs p b r)
    (i : I) (w : World refs p T) (h : holds refs p tag r b i w) :
    answers refs p tag r b i (fill refs p w) := by
  intro on
  obtain ⟨x,wx,fit⟩ := h on
  obtain ⟨ext,eq⟩ := (IdentityCompact.split ..).mp fit
  let s := index refs i
  let t := inputs refs D (assess b r) s
  have g : (localAt refs D s).model.admissible t := (ok i on).1
  cases f : fixed (number refs (index refs i)) with
  | false =>
    refine ⟨x,?_,wx,ext⟩
    simpa [atHistory,fill,f] using eq f
  | true =>
    have y := (localAt refs D s).registered.realizable (entry (number refs s)).proved t g
    have same := fixed_same _ f _ _ x y.choose g wx y.choose_spec
    refine ⟨y.choose,?_,y.choose_spec,?_⟩
    · change fixed (number refs s) = true at f
      change fill refs p w ⟨.inr s,t⟩ = some y.choose
      simp only [fill,f,if_true,dif_pos g]
    · have e : (D).write i x = (D).write i y.choose := (ok i on).2 _ _ wx y.choose_spec same
      rw [← e]
      exact ext

end Obligations.Audit.BookCoherence
