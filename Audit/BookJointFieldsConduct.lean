import Audit.BookJointFieldsCompact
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

variable {J A : Type} [DecidableEq A]

def compatible (rows : J → W → List (Content A)) :=
  ∃ w, Sol w ∧ ∃ z, ∀ j, BookJointChoice.covers z (rows j w)

def passes (rows : J → W → List (Content A)) (js : List J) (w : W) :=
  BookJointChoice.solve (js.map fun j => rows j w) ≠ []

theorem conduct (active : Active) (valid : Valid) (rows : J → W → List (Content A))
    (localF : ∀ j, localRead refs p tag r scope (rows j)) :
    compatible refs p tag r scope rows ↔
      ∀ js, ∃ w, Sol w ∧ passes refs p rows js w := by
  constructor
  · rintro ⟨w,ok,z,h⟩ js
    exact ⟨w,ok,(BookJointChoice.finite _).mp ⟨z,h⟩ js⟩
  intro small
  have check : ∀ js, refutable refs p tag r scope (passes refs p rows js) := by
    intro js w ok bad
    obtain ⟨xs,g⟩ := readList refs p tag r scope rows localF js w ok
    refine ⟨xs,fun y good h => ?_⟩
    unfold passes
    have e := g y good h
    dsimp only at e
    rw [← e]
    exact bad
  have fin : ∀ batch : List (List J), ∃ w, Sol w ∧ ∀ js ∈ batch, passes refs p rows js w := by
    intro batch
    obtain ⟨w,ok,h⟩ := small (batch.bind id)
    let f := fun j => rows j w
    obtain ⟨z,yes⟩ := (BookJointChoice.viable_iff f _).mpr h
    refine ⟨w,ok,fun js hit => (BookJointChoice.viable_iff f js).mp ?_⟩
    exact ⟨z,fun j m => yes j (BookJointChoice.bind_mem.mpr ⟨js,hit,m⟩)⟩
  obtain ⟨w,ok,all⟩ := (compact refs p tag r scope active valid _ check).mpr fin
  exact ⟨w,ok,(BookJointChoice.finite _).mpr all⟩

theorem failure (active : Active) (valid : Valid) (rows : J → W → List (Content A))
    (localF : ∀ j, localRead refs p tag r scope (rows j)) :
    ¬ compatible refs p tag r scope rows ↔
      ∃ js, ∀ w, Sol w → BookJointChoice.solve (List.map (fun j => rows j w) js) = [] := by
  rw [conduct refs p tag r scope active valid rows localF]
  constructor
  · intro no
    apply Classical.byContradiction
    intro deny
    apply no
    intro js
    apply Classical.byContradiction
    intro bad
    exact deny ⟨js,fun w ok => Classical.byContradiction fun ne => bad ⟨w,ok,ne⟩⟩
  rintro ⟨js,bad⟩ all
  obtain ⟨w,ok,h⟩ := all js
  exact h (bad w ok)

end Obligations.Audit.BookJointFields
