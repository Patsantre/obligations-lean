import Audit.BookPinsScope
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V) (b : Assessment H Unit) (r : Profile)

abbrev Raw (s : Slot refs) := Answer refs (data refs p) s

def view (s : Slot refs) (x : Raw refs p s) : Raw refs p s → Prop :=
  same (number refs s) (localAt refs (data refs p) s).model (inputs refs (data refs p) (assess b r) s) x

theorem self (s : Slot refs) (x : Raw refs p s) : view refs p b r s x x := by
  unfold view same
  split
  · exact fun _ _ _ _ _ => Iff.rfl
  · rfl

theorem faithful (s : Slot refs) (x y : Raw refs p s) :
    view refs p b r s x = view refs p b r s y ↔ view refs p b r s x y := by
  constructor
  · intro eq
    rw [eq]
    exact self ..
  intro h
  funext z
  apply propext
  unfold view same at *
  by_cases t : restricted (number refs s) = true <;> simp only [t, if_pos, if_neg, Bool.false_eq_true, not_false_eq_true] at h ⊢
  · exact ⟨fun a n c f d g => (h n c f d g).symm.trans (a n c f d g),
      fun a n c f d g => (h n c f d g).trans (a n c f d g)⟩
  · rw [h]

def Value : K ⊕ Slot refs → Type
  | .inl k => V k
  | .inr s => Raw refs p s → Prop

noncomputable def recording : Plan refs H (K ⊕ Slot refs) (Value refs p) where
  args := p.args
  facts := p.facts
  terms := p.terms
  active := p.active
  write i x := by
    letI := Classical.propDecidable
    exact fun
      | .inl k => p.write i x k
      | .inr s => if e : index refs i = s then
          some (view refs p b r s (e ▸ (show Raw refs p (index refs i) from x))) else none

theorem valid :
    validAt refs (recording refs p b r) b r ↔ validAt refs p b r := by
  constructor
  · intro h i on
    refine ⟨(h i on).1,fun x y wx wy eq => ?_⟩
    funext k
    exact congrFun ((h i on).2 x y wx wy eq) (.inl k)
  intro h i on
  refine ⟨(h i on).1,fun x y wx wy eq => ?_⟩
  funext k
  cases k with
  | inl k => exact congrFun ((h i on).2 x y wx wy eq) k
  | inr s =>
    simp only [row,data,recording]
    split
    · rename_i e
      subst s
      exact congrArg some ((faithful refs p b r _ x y).mpr eq)
    · rfl

end Obligations.Audit.BookAnswers
