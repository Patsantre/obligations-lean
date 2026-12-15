import Audit.BookGroundWriter
namespace Obligations.Audit.BookGround
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "A" => Assessment H Unit
local notation "M" => registry refs p (domain scope r)
local notation "L" => label refs p tag r
local notation "Req" => Subtype scope × I
local notation "Sol" => fits refs p tag r scope

def result (w : W) (b : A) : Result refs D :=
  (fun k => w ⟨.inl k,tag b k⟩,
   fun i => if p.active i b then pick refs p tag r w b (index refs i) else none)

theorem registry_exact (w : W) (b : A) :
    Witness M (assess b r) (result refs p tag r w b) ↔
      ∀ i, answers refs p tag r b i w := by
  constructor
  · intro h i on
    have base := ((RegistryIdentity.witness ..).mp h).1
    obtain ⟨x,e,a,g⟩ := RegistryModel.projection _ _ _ _ base i on
    change (if p.active i b then pick refs p tag r w b (index refs i) else none) = some x at e
    change p.active i b = true at on
    rw [if_pos on] at e
    exact ⟨x,e,a,g⟩
  intro h
  apply RegistryIdentity.assemble refs D (domain scope r) (assess b r)
    (fun k => w ⟨.inl k,tag b k⟩) (pick refs p tag r w b)
  rintro s ⟨i,rfl,on⟩
  obtain ⟨x,e,a,_⟩ := h i on
  refine ⟨x,e,a,?_⟩
  intro j eq active
  obtain ⟨y,t,_,ext⟩ := h j active
  have move (s : Slot refs) (z : Answer refs D s) (hit : pick refs p tag r w b s = some z)
      (u : index refs j = s) : u.symm ▸ z = y := by
    subst s
    exact Option.some.inj (hit.symm.trans t)
  rw [move _ x e eq]
  exact ext

def complete (w : W) :=
  ∀ fallback : Fields K T V, ∀ b, scope b →
    Witness M (assess b r)
      (result refs p tag r (rebuild refs p w (publish refs p tag r scope w) fallback) b)

theorem robust (w : W) (ok : Sol w) : complete refs p tag r scope w := by
  intro fallback b hb
  exact (registry_exact ..).mpr (free refs p tag r scope w ok fallback b hb)

theorem gaps (b : A) (i : I) (on : p.active i b = true)
    (c : (localAt refs D (index refs i)).Claim) :
    (M).gap (assess b r) ⟨i,c⟩ ↔
      (localAt refs D (index refs i)).model.gap (inputs refs D (assess b r) (index refs i)) c :=
  (RegistryIdentity.gap ..).trans (and_iff_right on)
end Obligations.Audit.BookGround
