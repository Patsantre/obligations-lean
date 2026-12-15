import Audit.BookJointFieldsPublish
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

variable (k : K) (t : T)
local notation "Pub" => fun w => BookGround.publish refs p tag r scope w k t

def silent (q : Req) (w : W) := ∀ v, ¬ wrote refs p tag r scope q w k t v

theorem sources (active : Active) (valid : Valid) :
    localRead refs p tag r scope (Pub) ↔
      ∃ qs, readers refs p tag r scope k t qs := by
  constructor
  · intro loc
    apply Classical.byContradiction
    intro no
    let test := fun i : Option (Req) => match i with
      | none => fun w => (Pub) w ≠ none
      | some q => silent refs p tag r scope k t q
    have closed : ∀ i, refutable refs p tag r scope (test i) := by
      intro i w ok bad
      cases i with
      | none =>
        obtain ⟨xs,g⟩ := loc w ok
        refine ⟨xs,fun y good eq yes => bad ?_⟩
        change (Pub) w ≠ none
        rw [g y good eq]
        exact yes
      | some q =>
        refine ⟨[q],fun y _ eq yes => bad ?_⟩
        intro v h
        apply yes v
        unfold wrote at h ⊢
        rwa [← eq q (.head _)]
    have fin : ∀ js : List (Option (Req)), ∃ w, Sol w ∧ ∀ i ∈ js, test i w := by
      intro js
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨js.bind Option.toList,fun w ok v hit => ?_⟩
      apply Classical.byContradiction
      intro absent
      apply bad
      refine ⟨w,ok,?_⟩
      rintro (_|q) m
      · change (Pub) w ≠ none
        simp [hit]
      intro u h
      have e := (evidence refs p tag r scope active w ok k t u).mpr ⟨q,h⟩
      have same := Option.some.inj (e.symm.trans hit)
      subst u
      exact absent ⟨q,BookJointChoice.bind_mem.mpr ⟨_,m,.head _⟩,h⟩
    obtain ⟨w,ok,h⟩ := (compact refs p tag r scope active valid test closed).mpr fin
    apply h none
    cases e : (Pub) w with
    | none => rfl
    | some v =>
      obtain ⟨q,m⟩ := (evidence refs p tag r scope active w ok k t v).mp e
      exact False.elim (h (some q) v m)
  rintro ⟨qs,all⟩ w ok
  exact ⟨qs,fun y good => agreeAt refs p tag r scope active k t qs all w y ok good⟩

end Obligations.Audit.BookJointFields
