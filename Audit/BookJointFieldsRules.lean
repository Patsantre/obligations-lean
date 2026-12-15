import Audit.BookJointFieldsFacts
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

variable {J A : Type} [DecidableEq A] (guard : J → World refs p T → Prop)
  (duty : J → List (Content A))

def joint :=
  ∃ w, Sol w ∧ ∃ z, ∀ j, guard j w → BookJointChoice.covers z (duty j)

noncomputable def activated (w : W) (js : List J) :=
  js.filter (fun j => @decide (guard j w) (Classical.propDecidable _))

theorem triggered (w : W) (js : List J) (j : J) :
    j ∈ activated refs p guard w js ↔ j ∈ js ∧ guard j w := by
  simp [activated,List.mem_filter]

def allowed (js : List J) (w : W) :=
  BookJointChoice.solve ((activated refs p guard w js).map duty) ≠ []

theorem allowed_exact (js : List J) (w : W) :
    allowed refs p guard duty js w ↔
      ∃ z, ∀ j ∈ js, guard j w → BookJointChoice.covers z (duty j) := by
  rw [allowed,← BookJointChoice.viable_iff]
  simp [BookJointChoice.viable,triggered]

theorem closed (pos : ∀ j, supported refs p tag r scope (guard j)) (js : List J) :
    refutable refs p tag r scope (allowed refs p guard duty js) := by
  intro w ok bad
  let ids := activated refs p guard w js
  obtain ⟨xs,g⟩ := facts refs p tag r scope ids guard pos w ok
    (fun j m => ((triggered refs p guard w js j).mp m).2)
  refine ⟨xs,fun y good eq pass => bad ?_⟩
  obtain ⟨z,h⟩ := (allowed_exact refs p guard duty js y).mp pass
  exact (allowed_exact ..).mpr ⟨z,fun j m b => h j m
    (g y good eq j ((triggered ..).mpr ⟨m,b⟩))⟩

theorem guarded (active : Active) (valid : Valid)
    (pos : ∀ j, supported refs p tag r scope (guard j)) :
    joint refs p tag r scope guard duty ↔
      ∀ js, ∃ w, Sol w ∧ allowed refs p guard duty js w := by
  constructor
  · rintro ⟨w,ok,z,h⟩ js
    exact ⟨w,ok,(allowed_exact ..).mpr ⟨z,fun j _ => h j⟩⟩
  intro small
  have fin : ∀ batch : List (List J), ∃ w, Sol w ∧ ∀ js ∈ batch, allowed refs p guard duty js w := by
    intro batch
    obtain ⟨w,ok,pass⟩ := small (batch.bind id)
    obtain ⟨z,h⟩ := (allowed_exact ..).mp pass
    exact ⟨w,ok,fun js m => (allowed_exact ..).mpr ⟨z,fun j u =>
      h j (BookJointChoice.bind_mem.mpr ⟨js,m,u⟩)⟩⟩
  obtain ⟨w,ok,h⟩ := (compact refs p tag r scope active valid _
    (closed refs p tag r scope guard duty pos)).mpr fin
  let f := fun j : Subtype (fun j => guard j w) => duty j.val
  have all : ∃ z, ∀ j, BookJointChoice.covers z (f j) := by
    rw [BookJointChoice.finite]
    intro js
    obtain ⟨z,g⟩ := (allowed_exact ..).mp (h (js.map Subtype.val))
    exact (BookJointChoice.viable_iff f js).mp
      ⟨z,fun j m => g j.val (List.mem_map.mpr ⟨j,m,rfl⟩) j.property⟩
  obtain ⟨z,g⟩ := all
  exact ⟨w,ok,z,fun j m => g ⟨j,m⟩⟩

end Obligations.Audit.BookJointFields
