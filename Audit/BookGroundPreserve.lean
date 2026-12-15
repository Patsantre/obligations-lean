import Audit.BookGroundStrong
import Audit.BookCoherenceJoin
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
theorem preserve (fallback : Outcome K V)
    (ok : ∀ b, scope b → validAt refs p b r)
    (o : Assessment H Unit → IdentityCompact.Sheet refs D)
    (fit : ∀ b, scope b → ∀ i, IdentityCompact.satisfies refs D (assess b r) i (o b))
    (eq : agrees refs p tag r scope o) : ∃ w, fits refs p tag r scope w ∧ ∀ b, scope b → ∀ k, w ⟨.inl k,tag b k⟩ = o b (.inl k) := by
  letI := Classical.propDecidable
  let base := IdentityCompact.combine refs D fallback (fun _ => none)
  let w : World refs p T := fun k =>
    if h : ∃ b, scope b ∧ label refs p tag r b k.1 = k.2 then o h.choose k.1 else base k.1
  have sameAt (b : A) (hb : scope b) : atHistory refs p tag r b w = o b := by
    funext k
    have h : ∃ c, scope c ∧ label refs p tag r c k = label refs p tag r b k := ⟨b,hb,rfl⟩
    simp only [atHistory,w,dif_pos h]
    exact eq _ h.choose_spec.1 b hb k h.choose_spec.2
  refine ⟨fill refs p w,?_,fun b hb k => congrFun (sameAt b hb) (.inl k)⟩
  intro b hb i
  apply restore refs p tag r b (ok b hb) i
  unfold holds
  rw [sameAt b hb]
  exact fit b hb i


end Obligations.Audit.BookGround
