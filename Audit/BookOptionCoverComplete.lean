import Audit.BookOptionCoverMenus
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

theorem projected (v : Vld) (on : Active) (cover : Covered) (w : W) :
    ∃ u ∈ Pool, ∀ q : Req, answers refs p tag r q.1.val q.2 w → Pinned u q w := by
  obtain ⟨u,m,h⟩ := @partial_cover _ (Cell) (Classical.typeDecidableEq _) (Menu) base js w
    (fun j _ => inhabited _ _ _ j)
  exact ⟨u,m,fun q ok => ⟨ok,fun free => h _ (cover q free)
    (included _ _ _ _ _ v on base w q free ok)⟩⟩

theorem certificate (inh : ∃ b, scope b) (on : Active) (v : Vld) (cover : Covered) :
    Cert ↔ ∃ u ∈ Pool, BookHelly.pairs (Pinned u) := by
  constructor
  · intro cert
    obtain ⟨_,w,g⟩ := (BookGround.exact _ _ _ _ _ inh on).mp cert
    obtain ⟨u,m,h⟩ := projected _ _ _ _ _ base js v on cover w
    exact ⟨u,m,fun i j => ⟨w,h i (g _ i.1.property i.2),h j (g _ j.1.property j.2)⟩⟩
  rintro ⟨u,_,g⟩
  exact (BookLocalGlobal.certified_iff _ _ _ _ _ inh on).mpr ⟨v,u,g⟩

theorem choices : (Pool).length = Cost := @count _ (Cell) (Classical.typeDecidableEq _) _ _ _

end Obligations.Audit.BookOptionCover
