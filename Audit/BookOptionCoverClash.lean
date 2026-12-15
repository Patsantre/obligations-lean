import Audit.BookOptionCoverDefault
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

def relevant (q : Req) := variableAt refs scope q → key q ∈ js

def linked :=
  ∀ w : W, OK w → ∀ (i j : Req) (k : K) (t : T) (x y : V k),
    wrote refs p tag r scope i w k t x → wrote refs p tag r scope j w k t y →
      x ≠ y → relevant refs p tag r scope js i

theorem atValue (v : Vld) (q : Req) (w u : W) (k : K) (t : T) (z : V k)
    (h : wrote refs p tag r scope q w k t z) (g : Pinned w q u) : u ⟨.inl k,t⟩ = z := by
  obtain ⟨rfl,on,x,e,good,hit⟩ := h
  obtain ⟨y,f,law,write⟩ := g.1 on
  have eq : p.write q.2 x = p.write q.2 y := by
    cases a : Flex (index refs q.2) with
    | false => exact BookLocalGlobal.fixed_write _ _ _ _ v _ q.1.property _ on a _ _ good law
    | true => exact congrArg (p.write q.2) (Option.some.inj (e.symm.trans ((g.2 a).trans f)))
  rw [eq] at hit
  exact write k z hit

theorem reporting (w : W) (ok : OK w) (k : K) (t : T) (z : V k)
    (h : reports refs p tag r scope w k t z) :
    ∃ q, wrote refs p tag r scope q w k t z := by
  obtain ⟨b,hb,f,i,on,x,e,hit⟩ := h
  obtain ⟨y,g,law⟩ := ok b hb i on
  cases Option.some.inj (e.symm.trans g)
  exact ⟨(⟨b,hb⟩,i),f,on,x,e,law,hit⟩

theorem conflict (v : Vld) (link : linked refs p tag r scope js)
    (w : W) (ok : OK w) (bad : BookLocalGlobal.collision refs p tag r scope w) :
    ∃ i j, relevant refs p tag r scope js i ∧ relevant refs p tag r scope js j ∧
      ¬ Check w (i,j) := by
  obtain ⟨k,t,x,y,h,g,ne⟩ := bad
  obtain ⟨i,l⟩ := reporting _ _ _ _ _ w ok k t x h
  obtain ⟨j,z⟩ := reporting _ _ _ _ _ w ok k t y g
  refine ⟨i,j,link _ ok _ _ _ _ _ _ l z ne,link _ ok _ _ _ _ _ _ z l (Ne.symm ne),?_⟩
  rintro ⟨u,a,b⟩
  exact ne ((atValue _ _ _ _ _ v _ w u k t x l a).symm.trans (atValue _ _ _ _ _ v _ w u k t y z b))

end Obligations.Audit.BookOptionCover
