import Audit.BookOptionCoverComplete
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

def fitsPair (u : W) (ij : (Req) × (Req)) :=
  ∃ w, Pinned u ij.1 w ∧ Pinned u ij.2 w

def rows (xs : List ((Req) × (Req))) := xs.map Prod.fst ++ xs.map Prod.snd

def preserves (xs : List ((Req) × (Req))) :=
  ∀ u ∈ Pool, BookHelly.pairs (Pinned u) ↔ ∀ ij ∈ xs, fitsPair refs p tag r scope u ij

theorem sample :
    ∃ xs, xs.length ≤ Cost ∧ preserves refs p tag r scope base js xs := by
  obtain ⟨xs,h,s⟩ := BookBasis.chooseTests (Pool) (fun u ij => ¬ fitsPair refs p tag r scope u ij)
  rw [choices] at h
  refine ⟨xs,h,fun u m => ⟨fun ok ij _ => ok ij.1 ij.2,?_⟩⟩
  intro all i j
  apply Classical.byContradiction
  intro no
  obtain ⟨ij,mem,bad⟩ := s u m ⟨(i,j),no⟩
  exact bad (all ij mem)

theorem reduction (inh : ∃ b, scope b) (on : Active) (v : Vld) (cover : Covered)
    (xs : List ((Req) × (Req))) (keep : preserves refs p tag r scope base js xs) :
    Cert ↔ ∃ w, portion refs p tag r scope (rows scope xs) w := by
  constructor
  · intro cert
    obtain ⟨_,w,g⟩ := (BookGround.exact _ _ _ _ _ inh on).mp cert
    exact ⟨w,fun q _ => g _ q.1.property q.2⟩
  rintro ⟨w,h⟩
  obtain ⟨u,m,pins⟩ := projected _ _ _ _ _ base js v on cover w
  apply (certificate _ _ _ _ _ base js inh on v cover).mpr
  refine ⟨u,m,(keep u m).mpr (fun ij mem => ⟨w,pins _ (h _ ?_),pins _ (h _ ?_)⟩)⟩
  · exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨ij,mem,rfl⟩)
  exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨ij,mem,rfl⟩)

theorem bounded (inh : ∃ b, scope b) (on : Active) (v : Vld) (cover : Covered) :
    ∃ qs : List (Req), qs.length ≤ 2 * Cost ∧
      (Cert ↔ ∃ w, portion refs p tag r scope qs w) := by
  obtain ⟨xs,n,h⟩ := sample refs p tag r scope base js
  exact ⟨rows scope xs,by simp [rows];omega,reduction _ _ _ _ _ base js inh on v cover xs h⟩

end Obligations.Audit.BookOptionCover
