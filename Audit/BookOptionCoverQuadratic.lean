import Audit.BookOptionCoverMatch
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

variable (base : World refs p T) (js : List (BookCoherence.Key refs p T))
local notation "Covered" => coversChoices refs p tag r scope js
local notation "Menu" => menu refs p base
local notation "Pool" => @expand _ (Cell) (Classical.typeDecidableEq _) (Menu) base js
local notation "Cost" => size (Menu) js

local notation "Mark" => Option (Sigma (Cell))
local notation "Tags" => labels (Menu) js
local notation "PairD" => (Req) × (Req)
local notation "Bound" => total (Menu) js + 1

local notation "ID" => mark refs p tag r scope
local notation "Check" => fitsPair refs p tag r scope
def blocked (ab : (Mark) × (Mark)) (ij : PairD) :=
  ∃ w, ID w ij.1 = ab.1 ∧ ID w ij.2 = ab.2 ∧ ¬ Check w ij

theorem quadratic (cover : Covered) :
    ∃ xs, xs.length ≤ (Bound) * (Bound) ∧ preserves refs p tag r scope base js xs := by
  obtain ⟨xs,n,h⟩ := BookBasis.chooseTests (square (Tags)) (blocked refs p tag r scope)
  rw [squares,length_labels] at n
  refine ⟨xs,n,fun u m => ⟨fun g ij _ => g ij.1 ij.2,?_⟩⟩
  intro g i j
  apply Classical.byContradiction
  intro no
  have mem : (ID u i,ID u j) ∈ square (Tags) :=
    BookJointChoice.bind_mem.mpr ⟨_,present _ _ _ _ _ base js cover u m i,
      List.mem_map.mpr ⟨_,present _ _ _ _ _ base js cover u m j,rfl⟩⟩
  obtain ⟨⟨l,r⟩,b,w,e,f,bad⟩ := h _ mem ⟨(i,j),u,rfl,rfl,no⟩
  have left : matchesKey refs p u (ID w l) := by
    change ID w l = ID u i at e
    rw [e];exact own _ _ _ _ _ u i
  have right : matchesKey refs p u (ID w r) := by
    change ID w r = ID u j at f
    rw [f];exact own _ _ _ _ _ u j
  have ok := g (l,r) b
  simp only [fitsPair,same _ _ _ _ _ u w l left,same _ _ _ _ _ u w r right] at ok
  exact bad ok

theorem best (cover : Covered) :
    ∃ xs, xs.length ≤ min (Cost) ((Bound) * (Bound)) ∧ preserves refs p tag r scope base js xs := by
  by_cases le : Cost ≤ (Bound) * (Bound)
  · rw [Nat.min_eq_left le]
    exact sample ..
  rw [Nat.min_eq_right (by omega)]
  exact quadratic _ _ _ _ _ base js cover

theorem archive (inh : ∃ b, scope b) (on : Active) (v : Vld) (cover : Covered) :
    ∃ qs : List (Req), qs.length ≤ 2 * min (Cost) ((Bound) * (Bound)) ∧
      (Cert ↔ ∃ w, portion refs p tag r scope qs w) := by
  obtain ⟨xs,n,h⟩ := best refs p tag r scope base js cover
  exact ⟨rows scope xs,by simp only [rows,List.length_append,List.length_map];omega,
    reduction _ _ _ _ _ base js inh on v cover xs h⟩

end Obligations.Audit.BookOptionCover
