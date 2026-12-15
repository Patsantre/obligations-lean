import Audit.BookOptionCoverSmall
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

local notation "key" => keyOf refs p tag r scope
local notation "Std" => BookLocalGlobal.selectLocal refs p base
local notation "Candidates" => @expand _ (Cell) (Classical.typeDecidableEq _) (Menu) (Std) js
local notation "OK" => BookLocalGlobal.legal refs p tag r scope
local notation "Check" => fitsPair refs p tag r scope
local notation "ID" => mark refs p tag r scope

theorem relevantProjection (v : Vld) (on : Active) (w : W) :
    ∃ u ∈ Candidates, ∀ q, relevant refs p tag r scope js q →
      answers refs p tag r q.1.val q.2 w → Pinned u q w := by
  obtain ⟨u,m,g⟩ := @partial_cover _ (Cell) (Classical.typeDecidableEq _) (Menu) (Std) js w
    (fun j _ => inhabited _ _ _ j)
  exact ⟨u,m,fun q rel ok => ⟨ok,fun f => g _ (rel f) (included _ _ _ _ _ v on base w q f ok)⟩⟩

theorem finiteChoices (inh : ∃ b, scope b) (on : Active) (v : Vld)
    (shape : proper refs p tag r scope js) (link : linked refs p tag r scope js) :
    Cert ↔ ∃ u ∈ Candidates, ¬ BookLocalGlobal.collision refs p tag r scope u := by
  rw [BookGround.exact _ _ _ _ _ inh on]
  constructor
  · rintro ⟨_,w,h⟩
    obtain ⟨u,m,g⟩ := relevantProjection _ _ _ _ _ base js v on w
    refine ⟨u,m,fun bad => ?_⟩
    obtain ⟨i,j,a,b,no⟩ := conflict _ _ _ _ _ js v link u (good _ _ _ _ _ _ _ v shape u m) bad
    exact no ⟨w,g i a (h _ i.1.property i.2),g j b (h _ j.1.property j.2)⟩
  rintro ⟨u,m,no⟩
  exact ⟨v,_,BookLocalGlobal.publishable _ _ _ _ _ u (good _ _ _ _ _ _ _ v shape u m) no⟩

theorem infinite (inh : ∃ b, scope b) (on : Active) (v : Vld)
    (shape : proper refs p tag r scope js) (link : linked refs p tag r scope js) :
    ∃ qs : List (Req), qs.length ≤ 2 * ((Bound) * (Bound)) ∧
      (Cert ↔ ∃ w, portion refs p tag r scope qs w) := by
  obtain ⟨xs,n,h,rel⟩ := small _ _ _ _ _ base js v shape link
  refine ⟨rows scope xs,by simp only [rows,List.length_append,List.length_map];omega,?_⟩
  constructor
  · intro cert
    obtain ⟨_,w,g⟩ := (BookGround.exact _ _ _ _ _ inh on).mp cert
    exact ⟨w,fun q _ => g _ q.1.property q.2⟩
  rintro ⟨w,g⟩
  obtain ⟨u,m,c⟩ := relevantProjection _ _ _ _ _ base js v on w
  apply (finiteChoices _ _ _ _ _ base js inh on v shape link).mpr
  refine ⟨u,m,h _ m (fun ij b => ⟨w,c _ (rel ij b).1 (g _ ?_),c _ (rel ij b).2 (g _ ?_)⟩)⟩
  · exact List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨ij,b,rfl⟩)
  exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨ij,b,rfl⟩)

end Obligations.Audit.BookOptionCover
