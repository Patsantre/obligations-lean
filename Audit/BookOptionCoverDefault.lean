import Audit.BookOptionCoverQuadratic
namespace Obligations.Audit.BookOptionCover
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem outside {J : Type} {U : J → Type} [DecidableEq J]
    (menu : ∀ j, List (U j)) (base : ∀ j, U j) (js : List J) (w : ∀ j, U j)
    (m : w ∈ expand menu base js) (j : J) (b : j ∉ js) : w j = base j := by
  induction js generalizing w with
  | nil => simp [expand] at m;rw [m]
  | cons k js ih =>
    obtain ⟨x,_,z,mem,rfl⟩ := (show ∃ x ∈ menu k, ∃ z ∈ expand menu base js, setAt z k x = w from by
      simpa only [expand,BookJointChoice.bind_mem,List.mem_map] using m)
    have e : k ≠ j := by intro eq;subst k;exact b (.head _)
    exact (dif_neg e).trans (ih _ mem fun h => b (.tail _ h))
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

def proper := ∀ k ∈ js, ∃ q : Req, variableAt refs scope q ∧ key q = k

theorem good (v : Vld) (shape : proper refs p tag r scope js)
    (u : W) (m : u ∈ Candidates) : OK u := by
  intro b hb i on
  let q : Req := (⟨b,hb⟩,i)
  obtain ⟨x,e,g⟩ := BookLocalGlobal.generated refs p tag r scope v base b hb i on
  by_cases h : key q ∈ js
  · have free : variableAt refs scope q := by
      obtain ⟨z,f,same⟩ := shape _ h
      have eq : index refs z.2 = index refs q.2 := Sum.inr.inj (congrArg Sigma.fst same)
      unfold variableAt at *
      rwa [←eq]
    have hit := @in_menu _ (Cell) (Classical.typeDecidableEq _) (Menu) (Std) js u m _ h
    let s := index refs i
    let t := inputs refs D (assess b r) s
    have law := BookEnumerate.exact_outcomes (number refs s) (p.args s) t free (v b hb i on).1
    have found := (law x).mpr g
    change u ⟨.inr s,t⟩ ∈ menu refs p base ⟨.inr s,t⟩ at hit
    simp only [menu] at hit
    cases l : BookEnumerate.outcomes (number refs s) (p.args s) t with
    | nil => rw [l] at found;cases found
    | cons y ys =>
      rw [l] at hit
      obtain ⟨z,mem,eq⟩ := List.mem_map.mp (show u ⟨.inr s,t⟩ ∈ (y::ys).map some from hit)
      exact ⟨z,eq.symm,(law z).mp (l.symm ▸ mem)⟩
  exact ⟨x,(@outside _ (Cell) (Classical.typeDecidableEq _) (Menu) (Std) js u m _ h).trans e,g⟩

end Obligations.Audit.BookOptionCover
