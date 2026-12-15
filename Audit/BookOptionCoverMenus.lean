import Audit.BookOptionCoverProduct
namespace Obligations.Audit.BookOptionCover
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
local notation "Sol" => BookGround.fits refs p tag r scope

open BookGround
local notation "Vld" => ∀ b, scope b → validAt refs p b r
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Cert" => certified refs p tag r scope

local notation "KeyD" => BookCoherence.Key refs p T
local notation "Cell" => fun k : KeyD => IdentityCompact.Cell refs (data refs p) k.1
local notation "Flex" => BookLocalGlobal.flexible refs
local notation "Pinned" => BookLocalGlobal.pin refs p tag r scope

def keyOf (q : Req) : KeyD :=
  ⟨.inr (index refs q.2), label refs p tag r q.1.val (.inr (index refs q.2))⟩

def variableAt (q : Req) := Flex (index refs q.2) = true

def coversChoices (js : List (KeyD)) :=
  ∀ q : Req, variableAt refs scope q → keyOf refs p tag r scope q ∈ js

def menu (base : W) (k : KeyD) : List ((Cell) k) :=
  match k with
  | ⟨.inl k,t⟩ => [base ⟨.inl k,t⟩]
  | ⟨.inr s,t⟩ =>
    let xs := BookEnumerate.outcomes (number refs s) (p.args s) t
    if xs.isEmpty then [none] else xs.map some

theorem inhabited (base : W) (k : KeyD) : ∃ x, x ∈ menu refs p base k := by
  obtain ⟨k,t⟩ := k
  cases k with
  | inl k => exact ⟨_,.head _⟩
  | inr s =>
    simp only [menu]
    cases BookEnumerate.outcomes (number refs s) (p.args s) t with
    | nil => exact ⟨_,.head _⟩
    | cons x xs => exact ⟨some x,.head _⟩

theorem included (v : Vld) (on : Active) (base w : W) (q : Req)
    (free : variableAt refs scope q) (ok : answers refs p tag r q.1.val q.2 w) :
    w (keyOf refs p tag r scope q) ∈ menu refs p base (keyOf refs p tag r scope q) := by
  let s := index refs q.2
  let t := inputs refs D (assess q.1.val r) s
  have a := on _ q.1.property q.2
  obtain ⟨x,e,g,_⟩ := ok a
  have good : x ∈ BookEnumerate.outcomes (number refs s) (p.args s) t :=
    (BookEnumerate.exact_outcomes _ _ _ free (v _ q.1.property q.2 a).1 x).mpr g
  change w ⟨.inr s,t⟩ = some x at e
  change w ⟨.inr s,t⟩ ∈ menu refs p base ⟨.inr s,t⟩
  rw [e]
  simp only [menu]
  cases l : BookEnumerate.outcomes (number refs s) (p.args s) t with
  | nil => rw [l] at good;cases good
  | cons y ys =>
    rw [l] at good
    exact List.mem_map.mpr ⟨x,good,rfl⟩

end Obligations.Audit.BookOptionCover
