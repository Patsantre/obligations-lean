import Audit.BookSpectrumBasis
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I K : Type} {V : K → Type}

variable (ks : List K) (rows : I → List (Report K V))

def part (xs : List I) (o : Outcome K V) :=
  ∃ w, same ks w o ∧ ∀ i ∈ xs, describes (rows i) w

def whole (o : Outcome K V) :=
  ∃ w, same ks w o ∧ ∀ i, describes (rows i) w

theorem locally (o : Outcome K V) : whole ks rows o ↔ ∀ xs, part ks rows xs o := by
  let tests := fun i => FiniteCharacter.single (describes (rows i)) (rows i) (fun _ => Iff.rfl)
  exact BookGround.Restrictions.compact (fun i => describes (rows i))
    (fun k v => k ∈ ks → v = o k) tests

theorem finite_pattern (xs : List I) :
    ∃ ps, ∀ o, part ks rows xs o ↔ permits ks ps o := by
  letI : ∀ k, DecidableEq (V k) := fun _ => Classical.typeDecidableEq _
  obtain ⟨us,_,d⟩ := BookBasis.finiteKeys ((xs.map rows).bind id)
  refine ⟨patterns us (xs.map rows),fun o => ?_⟩
  rw [projection,part]
  apply exists_congr
  intro w
  rw [patterns_exact _ _ d]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    intro r m
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
    exact h _ b
  rintro ⟨a,h⟩
  exact ⟨a,fun i b => h _ (List.mem_map.mpr ⟨i,b,rfl⟩)⟩

theorem finite_projection :
    ∃ xs, ∀ o, whole ks rows o ↔ part ks rows xs o := by
  let ps := fun xs => (finite_pattern ks rows xs).choose
  obtain ⟨sets,g⟩ := finite_basis ks ps
  refine ⟨sets.bind id,fun o => ?_⟩
  constructor
  · exact fun a => (locally ..).mp a _
  rintro ⟨w,a,h⟩
  apply (locally ..).mpr
  intro xs
  apply ((finite_pattern ks rows xs).choose_spec o).mpr
  apply (g o).mpr
  intro ys m
  apply ((finite_pattern ks rows ys).choose_spec o).mp
  exact ⟨w,a,fun i b => h _ (BookJointChoice.bind_mem.mpr ⟨ys,m,b⟩)⟩

end Obligations.Audit.BookSpectrum
