import Audit.BookGroundRestrictions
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

def obeys (allow : ∀ k, T → V k → Prop) (w : W) :=
  ∀ k t, allow k t (w ⟨.inl k,t⟩)

def portion (xs : List (Req)) (w : W) := ∀ q ∈ xs, answers refs p tag r q.1.val q.2 w

def onWorld (allow : ∀ k, T → V k → Prop) :
    ∀ j : BookCoherence.Key refs p T, IdentityCompact.Cell refs D j.1 → Prop
  | ⟨.inl k,t⟩,v => allow k t v
  | ⟨.inr _,_⟩,_ => True

theorem meets (allow : ∀ k, T → V k → Prop) (w : W) :
    obeys refs p allow w ↔ Restrictions.permitted (onWorld refs p allow) w := by
  constructor
  · intro h
    rintro ⟨k|s,t⟩
    · exact h k t
    trivial
  exact fun h k t => h ⟨.inl k,t⟩

theorem constrained (ok : ∀ b, scope b → validAt refs p b r)
    (allow : ∀ k, T → V k → Prop) :
    (∃ w, Sol w ∧ obeys refs p allow w) ↔
      ∀ xs : List (Req), ∃ w, portion refs p tag r scope xs w ∧ obeys refs p allow w := by
  constructor
  · rintro ⟨w,h,g⟩ xs
    exact ⟨w,fun q _ => h _ q.1.property q.2,g⟩
  intro pass
  let tasks := fun q : (Req) => holds refs p tag r q.1.val q.2
  have tests' : ∀ i, FiniteCharacter.Tests (tasks i) :=
    fun q => BookCoherence.tests refs p tag r _ (ok _ q.1.property) q.2
  have hit : ∃ w, Restrictions.permitted (onWorld refs p allow) w ∧ ∀ i, tasks i w := by
    apply (Restrictions.compact tasks (onWorld refs p allow) tests').mpr
    intro xs
    obtain ⟨w,h,g⟩ := pass xs
    exact ⟨w,(meets ..).mp g,fun q m => forget refs p tag r _ _ w (h q m)⟩
  obtain ⟨w,g,h⟩ := hit
  exact ⟨fill refs p w,fun b hb i => restore refs p tag r b (ok b hb) i w (h (⟨b,hb⟩,i)),
    fun k t => (meets ..).mpr g k t⟩
end Obligations.Audit.BookGround
