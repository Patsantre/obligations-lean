import Audit.BookSourceSheet
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V) (b : Assessment H Unit) (r : Profile)

def retain (z y : Ledger refs p) :=
  ∀ s, fixed (number refs s) = true → y s = z s

theorem repair (ok : validAt refs p b r) (z : Ledger refs p) (hz : realized refs p b r z)
    (o : Outcome K V) :
    common refs (data refs p) (assess b r) o ↔
      ∃ y, retain refs p z y ∧ realized refs p b r y ∧ links refs p b r y o := by
  constructor
  · intro all
    obtain ⟨t,rfl,w⟩ := (preserve refs p b r o).mp all
    let x : Ledger refs p := fun s => t (.inr s)
    obtain ⟨hx,fit⟩ := (joined refs p b r ok x (forget refs p t)).mp (by
      have e : join refs p x (forget refs p t) = t := by funext k; cases k <;> rfl
      rw [e]
      exact w)
    let y : Ledger refs p := fun s => if fixed (number refs s) then z s else x s
    have unchanged (s) (h : used refs (data refs p) (assess b r) s) : y s = x s := by
      dsimp only [y]
      split
      · rename_i det
        obtain ⟨u,wu,eu⟩ := hz s h
        obtain ⟨v,wv,ev⟩ := hx s h
        obtain ⟨i,rfl,on⟩ := h
        exact eu.trans (((faithful refs p b r _ u v).mpr
          (fixed_same _ det _ _ _ _ (ok i on).1 wu wv)).trans ev.symm)
      · rfl
    refine ⟨y,fun s h => if_pos h,?_,?_⟩
    · intro s h
      rw [unchanged s h]
      exact hx s h
    intro i on u m
    rw [unchanged _ ⟨i,rfl,on⟩] at m
    exact fit i on u m
  rintro ⟨y,_,hy,fit⟩
  exact (preserve refs p b r o).mpr ⟨join refs p y o,rfl,(joined refs p b r ok y o).mpr ⟨hy,fit⟩⟩

theorem changed (z y : Ledger refs p) (keep : retain refs p z y) (i : I)
    (diff : y (index refs i) ≠ z (index refs i)) :
    (refs i).number = ⟨.security,4⟩ ∨ (refs i).number = ⟨.security,11⟩ ∨
    (refs i).number = ⟨.security,19⟩ ∨ (refs i).number = ⟨.security,21⟩ := by
  apply (BookPins.classification refs i).mp
  unfold BookPins.variableRow
  cases h : fixed (number refs (index refs i))
  · rfl
  · exact (diff (keep _ h)).elim

end Obligations.Audit.BookAnswers
