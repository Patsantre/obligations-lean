import Audit.BookGroundRegistry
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

def certified :=
  (∃ b, scope b) ∧ (∀ b, scope b → ∀ i, p.active i b = true) ∧
  (∀ b, scope b → validAt refs p b r) ∧
  JointlyRealizable M ∧ Compatible M ∧
  (∃ w, Sol w ∧ complete refs p tag r scope w ∧
    ∀ b, scope b → ∀ i, ∃ x,
      pick refs p tag r w b (index refs i) = some x ∧
      Witness (localAt refs D (index refs i)).model
        (inputs refs D (assess b r) (index refs i)) x ∧
      ∀ k v, p.write i x k = some v → publish refs p tag r scope w k (tag b k) = some v) ∧
  ∀ k t (law : V k → Prop), (∃ v, ¬ law v) → (∀ w, Sol w → law (w ⟨.inl k,t⟩)) →
    ∃ xs, shortest refs p tag r scope xs k t law ∧
      (∃ w, portion refs p tag r scope xs w) ∧
      ∀ w, portion refs p tag r scope xs w →
        ∃ q ∈ xs, wrote refs p tag r scope q w k t (w ⟨.inl k,t⟩)

theorem exact (inhabited : ∃ b, scope b) (active : ∀ b, scope b → ∀ i, p.active i b = true) :
    certified refs p tag r scope ↔ BookCoherence.uniform refs p tag r scope := by
  constructor
  · rintro ⟨_,_,ok,_,_,⟨w,h,_⟩,_⟩
    exact ⟨ok,w,h⟩
  intro u
  have j := (pointwise _ _ _ _ _ u).2
  obtain ⟨ok,w,h⟩ := u
  refine ⟨inhabited,active,ok,j,joint_implies_compatible _ j,⟨w,h,robust _ _ _ _ _ w h,?_⟩,?_⟩
  · intro b hb i
    have on := active b hb i
    obtain ⟨x,e,m,_⟩ := h b hb i on
    exact ⟨x,e,m,fun k v hit =>
      (publish_exact _ _ _ _ _ w h _ _ _).mpr ⟨b,hb,rfl,i,on,x,e,hit⟩⟩
  intro k t law alt bound
  obtain ⟨xs,g,hit⟩ := (shortest_exact _ _ _ _ _ ok k t law alt).mp bound
  exact ⟨xs,g,⟨w,fun q _ => h _ q.1.property q.2⟩,hit⟩

theorem finite_failure (inhabited : ∃ b, scope b) (active : ∀ b, scope b → ∀ i, p.active i b = true)
    (ok : ∀ b, scope b → validAt refs p b r) :
    ¬ certified refs p tag r scope ↔
      ∃ xs : List (Req), ¬ ∃ w, portion refs p tag r scope xs w := by
  rw [exact _ _ _ _ _ inhabited active,BookCoherence.compact]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    exact h ⟨ok,fun xs => Classical.byContradiction fun bad => no ⟨xs,bad⟩⟩
  rintro ⟨xs,bad⟩ ⟨_,all⟩
  exact bad (all xs)
end Obligations.Audit.BookGround
