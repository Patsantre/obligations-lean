import Audit.BookOptionCoverInfinite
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

local notation "Written" => wrote refs p tag r scope
local notation "Ans" => BookHelly.row refs p tag r scope
local notation "Exposed" => relevant refs p tag r scope js

def shield :=
  ∀ w : W, OK w → ∀ (i j : Req) (k : K) (t : T) (x y : V k),
    Written i w k t x → Written j w k t y → x ≠ y → ¬ Exposed i →
      ∀ u, Ans i u → u ⟨.inl k,t⟩ = x

noncomputable def token (w : W) (i : Req) : Mark :=
  @ite _ (Exposed i) (Classical.propDecidable _) (ID w i) none

local notation "IDT" => token refs p tag r scope js

theorem token_in (w : W) (mem : w ∈ Candidates) (q : Req) : IDT w q ∈ Tags := by
  unfold token
  split
  · exact listed _ _ _ _ _ base js w mem q (by assumption)
  exact List.Mem.head _

theorem enforce (v : Vld) (law : shield refs p tag r scope js)
    (w : W) (ok : OK w) (i j : Req) (k : K) (t : T) (x y : V k)
    (l : Written i w k t x) (h : Written j w k t y) (ne : x ≠ y)
    (u : W) (a : Ans i u) (b : matchesKey refs p u (IDT w i)) :
    u ⟨.inl k,t⟩ = x := by
  by_cases rel : Exposed i
  · unfold token at b
    rw [if_pos rel] at b
    apply atValue _ _ _ _ _ v i w u k t x l
    rw [←same _ _ _ _ _ u w i b]
    exact ⟨a,fun _ => rfl⟩
  exact law w ok i j k t x y l h ne rel u a

def forbidden (ab : (Mark) × (Mark)) (ij : PairD) :=
  ∀ u, matchesKey refs p u ab.1 → matchesKey refs p u ab.2 →
    Ans ij.1 u → ¬ Ans ij.2 u

theorem prohibit (v : Vld) (law : shield refs p tag r scope js)
    (w : W) (ok : OK w) (bad : BookLocalGlobal.collision refs p tag r scope w) :
    ∃ i j, forbidden refs p tag r scope (IDT w i,IDT w j) (i,j) := by
  obtain ⟨k,t,x,y,h,g,ne⟩ := bad
  obtain ⟨i,l⟩ := reporting _ _ _ _ _ w ok k t x h
  obtain ⟨j,z⟩ := reporting _ _ _ _ _ w ok k t y g
  refine ⟨i,j,fun u a b c d => ?_⟩
  exact ne ((enforce _ _ _ _ _ js v law w ok i j k t x y l z ne u c a).symm.trans
    (enforce _ _ _ _ _ js v law w ok j i k t y x z l (Ne.symm ne) u d b))

end Obligations.Audit.BookOptionCover
