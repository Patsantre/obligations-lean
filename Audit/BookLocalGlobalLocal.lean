import Audit.BookLocalGlobalFamily
import Audit.BookGroundStrong
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false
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

open BookGround
local notation "Vld" => ∀ b, scope b → validAt refs p b r
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Cert" => certified refs p tag r scope

def legal (w : W) := ∀ b, scope b → ∀ i, p.active i b = true →
  ∃ x, pick refs p tag r w b (index refs i) = some x ∧
    Witness (localAt refs D (index refs i)).model (inputs refs D (assess b r) (index refs i)) x

def collision (w : W) := ∃ k t x y,
  reports refs p tag r scope w k t x ∧ reports refs p tag r scope w k t y ∧ x ≠ y

def retains (w u : W) :=
  ∀ b, scope b → ∀ i, p.active i b = true →
    pick refs p tag r w b (index refs i) = pick refs p tag r u b (index refs i)

noncomputable def selectLocal (base : W) : W := by
  letI := Classical.propDecidable
  rintro ⟨k,t⟩
  cases k with
  | inl k => exact base ⟨.inl k,t⟩
  | inr s =>
    exact if h : (localAt refs D s).model.admissible t then
      some ((localAt refs D s).registered.realizable (entry (number refs s)).proved t h).choose
    else none

theorem generated (v : Vld) (base : W) :
    legal refs p tag r scope (selectLocal refs p base) := by
  intro b hb i on
  let s := index refs i
  let t := inputs refs D (assess b r) s
  have valid : (localAt refs D s).model.admissible t := (v b hb i on).1
  have j := (localAt refs D s).registered.realizable (entry (number refs s)).proved t valid
  refine ⟨j.choose,?_,j.choose_spec⟩
  change selectLocal refs p base ⟨.inr s,t⟩ = _
  simp [selectLocal,valid,j]

end Obligations.Audit.BookLocalGlobal
