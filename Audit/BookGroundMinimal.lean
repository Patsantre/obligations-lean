import Audit.BookGroundFields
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

def same (w y : W) := ∀ b, scope b → ∀ i, p.active i b = true →
  pick refs p tag r w b (index refs i) = pick refs p tag r y b (index refs i)

def covers (w : W) (u : Partial K T V) :=
  ∀ k t v, reports refs p tag r scope w k t v → u k t = some v

def below (u y : Partial K T V) := ∀ k t v, u k t = some v → y k t = some v

theorem least (w : W) (ok : fits refs p tag r scope w) (u : Partial K T V) :
    covers refs p tag r scope w u ↔ below (publish refs p tag r scope w) u := by
  simp only [covers,below,publish_exact _ _ _ _ _ _ ok]

theorem same_publication (w y : W) (a : fits refs p tag r scope w)
    (b : fits refs p tag r scope y) (e : same refs p tag r scope w y) :
    publish refs p tag r scope w = publish refs p tag r scope y := by
  funext k t
  have eq (v : V k) : publish refs p tag r scope w k t = some v ↔
      publish refs p tag r scope y k t = some v := by
    rw [publish_exact _ _ _ _ _ _ a,publish_exact _ _ _ _ _ _ b]
    constructor
    · rintro ⟨d,h,q,i,on,x,g,l⟩
      exact ⟨d,h,q,i,on,x,(e d h i on).symm.trans g,l⟩
    rintro ⟨d,h,q,i,on,x,g,l⟩
    exact ⟨d,h,q,i,on,x,(e d h i on).trans g,l⟩
  cases h : publish refs p tag r scope w k t with
  | some v => exact ((eq v).mp h).symm
  | none =>
    cases g : publish refs p tag r scope y k t with
    | none => rfl
    | some v => have l := (eq v).mpr g; rw [h] at l; contradiction

noncomputable def fix (fallback : Fields K T V) (k : K) (t : T) (v : V k) : Fields K T V := by
  letI := Classical.propDecidable
  intro j u
  exact if e : j = k then if u = t then e.symm ▸ v else fallback j u else fallback j u

theorem free_exact (w : W) (ok : fits refs p tag r scope w) (k : K) (t : T) (v : V k) :
    (∃ y, fits refs p tag r scope y ∧ same refs p tag r scope w y ∧ y ⟨.inl k,t⟩ = v) ↔
      ∀ a, publish refs p tag r scope w k t = some a → a = v := by
  constructor
  · rintro ⟨y,h,e,l⟩ a m
    rw [same_publication _ _ _ _ _ _ _ ok h e,publish_exact _ _ _ _ _ _ h] at m
    exact (reports_value _ _ _ _ _ _ h _ _ _ m).symm.trans l
  intro h
  let f : Fields K T V := fun j u => w ⟨.inl j,u⟩
  let g := fix f k t v
  refine ⟨_,free _ _ _ _ _ _ ok g,fun _ _ _ _ => rfl,?_⟩
  change (publish refs p tag r scope w k t).getD (g k t) = v
  cases e : publish refs p tag r scope w k t with
  | some a => exact h _ e
  | none => simp [g,fix]
end Obligations.Audit.BookGround
