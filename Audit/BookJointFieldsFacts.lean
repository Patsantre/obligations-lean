import Audit.BookJointFieldsSources
namespace Obligations.Audit.BookJointFields
open ParagraphFields
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Consistency Composition Paragraphs RegistryIdentity LocalVariants BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I
local notation "Sol" => BookGround.fits refs p tag r scope
set_option quotPrecheck false
local notation "Row" => Report (BookCoherence.Key refs p T) (fun k => IdentityCompact.Cell refs D k.1)
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Valid" => ∀ b, scope b → validAt refs p b r

variable {U : Type}

def supported (fact : W → Prop) :=
  ∀ w, Sol w → fact w → ∃ xs, ∀ y, Sol y →
    agrees xs (view refs p tag r scope w) (view refs p tag r scope y) → fact y

theorem positive (active : Active) (k : K) (t : T) (v : V k) :
    supported refs p tag r scope (fun w => BookGround.publish refs p tag r scope w k t = some v) := by
  intro w ok yes
  obtain ⟨q,h⟩ := retains refs p tag r scope active w ok k t v yes
  exact ⟨[q],fun y good eq => h y good (eq q (.head _))⟩

theorem missing (active : Active) (valid : Valid) (k : K) (t : T) :
    supported refs p tag r scope (fun w => BookGround.publish refs p tag r scope w k t = none) ↔
      ∃ qs, readers refs p tag r scope k t qs := by
  rw [← sources refs p tag r scope k t active valid]
  constructor
  · intro absent w ok
    cases h : BookGround.publish refs p tag r scope w k t with
    | none =>
      obtain ⟨xs,c⟩ := absent w ok h
      exact ⟨xs,fun y good eq => h.trans (c y good eq).symm⟩
    | some v =>
      obtain ⟨xs,c⟩ := positive refs p tag r scope active k t v w ok h
      exact ⟨xs,fun y good eq => h.trans (c y good eq).symm⟩
  intro loc w ok nil
  obtain ⟨xs,c⟩ := loc w ok
  exact ⟨xs,fun y good eq => (c y good eq).symm.trans nil⟩

theorem anyFact (f : U → W → Prop)
    (ok : ∀ u, supported refs p tag r scope (f u)) :
    supported refs p tag r scope (fun w => ∃ u, f u w) := by
  rintro w good ⟨u,h⟩
  obtain ⟨xs,m⟩ := ok u w good h
  exact ⟨xs,fun y fit eq => ⟨u,m y fit eq⟩⟩

theorem facts (xs : List U) (f : U → W → Prop)
    (ok : ∀ u, supported refs p tag r scope (f u)) :
    supported refs p tag r scope (fun w => ∀ u ∈ xs, f u w) := by
  induction xs with
  | nil => exact fun _ _ _ => ⟨[],by simp⟩
  | cons u us ih =>
    intro w good all
    obtain ⟨front,h⟩ := ok u w good (all u (.head _))
    obtain ⟨tail,g⟩ := ih w good (fun i m => all i (.tail _ m))
    refine ⟨front ++ tail,fun y fit eq j mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|m
    · exact h y fit (fun i k => eq i ((BookJointChoice.mem_cat ..).mpr (.inl k)))
    exact g y fit (fun i k => eq i ((BookJointChoice.mem_cat ..).mpr (.inr k))) j m

end Obligations.Audit.BookJointFields
