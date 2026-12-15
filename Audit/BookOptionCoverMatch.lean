import Audit.BookOptionCoverLabels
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

def mark (u : W) (q : Req) : Mark :=
  if Flex (index refs q.2) then
    some ⟨keyOf refs p tag r scope q,u (keyOf refs p tag r scope q)⟩
  else none

def matchesKey (u : W) : Mark → Prop
  | none => True
  | some ⟨k,x⟩ => u k = x

local notation "ID" => mark refs p tag r scope

theorem present (cover : Covered) (u : W) (m : u ∈ Pool) (q : Req) : ID u q ∈ Tags := by
  unfold mark
  split
  · rename_i f
    have b := cover q f
    exact List.Mem.tail _ (BookJointChoice.bind_mem.mpr ⟨_,b,List.mem_map.mpr
      ⟨_,@in_menu _ (Cell) (Classical.typeDecidableEq _) (Menu) base js u m _ b,rfl⟩⟩)
  exact .head _

theorem own (u : W) (q : Req) : matchesKey refs p u (ID u q) := by
  unfold mark
  split
  · exact rfl
  trivial

theorem same (u w : W) (q : Req) (hit : matchesKey refs p u (ID w q)) :
    Pinned u q = Pinned w q := by
  funext x
  apply propext
  refine and_congr_right fun _ => forall_congr' fun f => ?_
  unfold mark at hit
  rw [if_pos f] at hit
  have eq : pick refs p tag r u q.1.val (index refs q.2) =
      pick refs p tag r w q.1.val (index refs q.2) := hit
  rw [eq]

end Obligations.Audit.BookOptionCover
