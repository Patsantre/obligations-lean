import Audit.BookPropagationAnswer
namespace Obligations.Audit.BookCoherence
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile)
local notation "D" => data refs p
local notation "Col" => IdentityCompact.Column (K := K) refs
local notation "Val" => IdentityCompact.Cell refs (data refs p)

def Label (T : Type) : Col → Type
  | .inl _ => T
  | .inr s => Assessment (localAt refs D s).History (localAt refs D s).Reading

def label (b : Assessment H Unit) : ∀ k, Label refs p T k
  | .inl k => tag b k
  | .inr s => inputs refs D (assess b r) s

abbrev Key (T : Type) := Sigma (Label refs p T)
abbrev World (T : Type) := Outcome (Key refs p T) (fun k => (Val) k.1)

def atHistory (b : Assessment H Unit) (w : World refs p T) : IdentityCompact.Sheet refs D :=
  fun k => w ⟨k,label refs p tag r b k⟩

noncomputable def liftLine (b : Assessment H Unit) (x : Report Col (Val)) :
    Report (Key refs p T) (fun k => (Val) k.1) :=
  letI := Classical.propDecidable
  fun k => if k.2 = label refs p tag r b k.1 then x k.1 else none

theorem lift_exact (b : Assessment H Unit) (x : Report Col (Val)) (w : World refs p T) :
    extendsReport w (liftLine refs p tag r b x) ↔
      extendsReport (atHistory refs p tag r b w) x := by
  constructor
  · intro h k v e
    exact h ⟨k,label refs p tag r b k⟩ v (by simp [liftLine,e])
  rintro h ⟨k,t⟩ v e
  by_cases eq : t = label refs p tag r b k
  · subst t
    exact h k v (by simpa [liftLine] using e)
  simp [liftLine,eq] at e

def holds (b : Assessment H Unit) (i : I) (w : World refs p T) :=
  IdentityCompact.satisfies refs D (assess b r) i (atHistory refs p tag r b w)

noncomputable def tests (b : Assessment H Unit) (ok : validAt refs p b r) (i : I) :
    FiniteCharacter.Tests (holds refs p tag r b i) := by
  let a := IdentityCompact.tests refs D (assess b r) ok i
  refine ⟨a.Index,fun j => (a.rows j).map (liftLine refs p tag r b),?_⟩
  intro w
  unfold holds
  rw [a.exact]
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨x,m,e⟩
    exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,(lift_exact ..).mpr e⟩
  rintro ⟨y,h,e⟩
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  exact ⟨x,m,(lift_exact ..).mp e⟩

end Obligations.Audit.BookCoherence
