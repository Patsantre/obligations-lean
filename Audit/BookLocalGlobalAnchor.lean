import Audit.BookLocalGlobalPublish
import Audit.BookEnumerateFlex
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
local notation "Sol" => BookGround.fits refs p tag r scope

open BookGround
local notation "Vld" => ∀ b, scope b → validAt refs p b r
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Cert" => certified refs p tag r scope

def flexible (s : Slot refs) := BookEnumerate.flexible (number refs s)

def pin (w : W) (q : Req) (u : W) :=
  answers refs p tag r q.1.val q.2 u ∧
    (flexible refs (index refs q.2) = true →
      pick refs p tag r w q.1.val (index refs q.2) = pick refs p tag r u q.1.val (index refs q.2))

noncomputable def patch (w : W) : W := by
  rintro ⟨k,t⟩
  cases k with
  | inl k => exact w ⟨.inl k,t⟩
  | inr s =>
    exact if flexible refs s then w ⟨.inr s,t⟩ else selectLocal refs p w ⟨.inr s,t⟩

theorem patched (w : W) (b : A) (s : Slot refs) :
    pick refs p tag r (patch refs p w) b s =
      if flexible refs s then pick refs p tag r w b s
      else pick refs p tag r (selectLocal refs p w) b s := by rfl

local notation "Pinned" => pin refs p tag r scope

theorem allowed (v : Vld) (w : W) (h : BookHelly.pairs (Pinned w)) :
    legal refs p tag r scope (patch refs p w) := by
  intro b hb i on
  simp only [patched]
  split
  · rename_i free
    let q : Req := (⟨b,hb⟩,i)
    obtain ⟨u,⟨a,e⟩,_⟩ := h q q
    obtain ⟨x,g,law,_⟩ := a on
    exact ⟨x,(e free).trans g,law⟩
  exact generated refs p tag r scope v w b hb i on

theorem fixed_write (v : Vld) (b : A) (hb : scope b) (i : I) (on : p.active i b = true)
    (e : flexible refs (index refs i) = false)
    (x y : Answer refs D (index refs i))
    (good : Witness (localAt refs D (index refs i)).model (inputs refs D (assess b r) (index refs i)) x)
    (other : Witness (localAt refs D (index refs i)).model (inputs refs D (assess b r) (index refs i)) y) :
    p.write i x = p.write i y := by
  have ok := v b hb i on
  simp [flexible,BookEnumerate.classification] at e
  exact ok.2 x y good other (fixed_same _ e _ _ _ _ ok.1 good other)

end Obligations.Audit.BookLocalGlobal
