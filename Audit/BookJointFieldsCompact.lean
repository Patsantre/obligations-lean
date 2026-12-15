import Audit.BookJointFieldsRestore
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

variable {J A : Type}

def refutable (test : W → Prop) :=
  ∀ w, Sol w → ¬ test w → ∃ xs, ∀ y, Sol y →
    agrees xs (view refs p tag r scope w) (view refs p tag r scope y) → ¬ test y

theorem compact (active : Active) (valid : Valid) (test : J → W → Prop)
    (localTest : ∀ j, refutable refs p tag r scope (test j)) :
    (∃ w, Sol w ∧ ∀ j, test j w) ↔
      ∀ js : List J, ∃ w, Sol w ∧ ∀ j ∈ js, test j w := by
  constructor
  · rintro ⟨w,ok,h⟩ js
    exact ⟨w,ok,fun j _ => h j⟩
  intro small
  let request : Option J → (W) → Prop := fun j w => ∀ i, j = some i → test i w
  have fin : ∀ js : List (Option J), ∃ w, Sol w ∧ ∀ j ∈ js, request j w := by
    intro js
    obtain ⟨w,h,ok⟩ := small (js.bind Option.toList)
    refine ⟨w,h,?_⟩
    rintro _ m j rfl
    exact ok j (BookJointChoice.bind_mem.mpr ⟨_,m,.head _⟩)
  have opts := bounded refs p tag r scope active valid
  obtain ⟨g,h⟩ := limitExists (Sol) (view refs p tag r scope) request
    (fun q => (opts q).choose) (fun w z q => (opts q).choose_spec w z) fin
  obtain ⟨w,ok,eq⟩ := realize refs p tag r scope active valid g (by
    intro xs
    obtain ⟨y,a,_,b⟩ := h xs none
    exact ⟨y,a,b⟩)
  refine ⟨w,ok,fun j => ?_⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨xs,deny⟩ := localTest j w ok fail
  obtain ⟨y,a,b,c⟩ := h xs (some j)
  rw [← eq] at c
  exact deny y a c (b j rfl)

def localRead (f : W → A) :=
  ∀ w, Sol w → ∃ xs, ∀ y, Sol y →
    agrees xs (view refs p tag r scope w) (view refs p tag r scope y) → f w = f y

theorem readList (f : J → W → A)
    (localF : ∀ j, localRead refs p tag r scope (f j)) (js : List J) :
    localRead refs p tag r scope (fun w => js.map (fun j => f j w)) := by
  induction js with
  | nil => exact fun _ _ => ⟨[],fun _ _ _ => rfl⟩
  | cons j js ih =>
    intro w ok
    obtain ⟨xs,b⟩ := localF j w ok
    obtain ⟨ys,c⟩ := ih w ok
    refine ⟨xs ++ ys,fun y good h => ?_⟩
    have e := b y good (fun i m => h i ((BookJointChoice.mem_cat ..).mpr (.inl m)))
    have u := c y good (fun i m => h i ((BookJointChoice.mem_cat ..).mpr (.inr m)))
    simp only [List.map_cons,e,u]

end Obligations.Audit.BookJointFields
