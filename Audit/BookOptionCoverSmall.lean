import Audit.BookOptionCoverClash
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

def edge (ab : (Mark) × (Mark)) (ij : PairD) :=
  ∀ w, matchesKey refs p w ab.1 → matchesKey refs p w ab.2 → ¬ Check w ij

theorem rejected (w : W) (i j : Req) (no : ¬ Check w (i,j)) :
    edge refs p tag r scope (ID w i,ID w j) (i,j) := by
  intro u a b h
  simp only [fitsPair,same _ _ _ _ _ u w i a,same _ _ _ _ _ u w j b] at h
  exact no h

theorem listed (w : W) (mem : w ∈ Candidates) (q : Req)
    (rel : relevant refs p tag r scope js q) : ID w q ∈ Tags := by
  unfold mark
  split
  · rename_i f
    have b := rel f
    exact List.Mem.tail _ (BookJointChoice.bind_mem.mpr ⟨_,b,List.mem_map.mpr
      ⟨_,@in_menu _ (Cell) (Classical.typeDecidableEq _) (Menu) (Std) js w mem _ b,rfl⟩⟩)
  exact .head _


def testable (xs : List (PairD)) :=
  ∀ w ∈ Candidates, (∀ ij ∈ xs, Check w ij) → ¬ BookLocalGlobal.collision refs p tag r scope w

theorem short {X : Type} (xs : List X) (f : X → Bool) :
    (xs.filter f).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases e : f x <;> simp [List.filter,e] <;> omega

theorem small (v : Vld) (shape : proper refs p tag r scope js) (link : linked refs p tag r scope js) :
    ∃ xs, xs.length ≤ (Bound) * (Bound) ∧ testable refs p tag r scope base js xs ∧
      ∀ ij ∈ xs, relevant refs p tag r scope js ij.1 ∧ relevant refs p tag r scope js ij.2 := by
  let sel := fun ab ij => edge refs p tag r scope ab ij ∧
    relevant refs p tag r scope js ij.1 ∧ relevant refs p tag r scope js ij.2
  obtain ⟨xs,n,h⟩ := BookBasis.chooseTests (square (Tags)) sel
  rw [squares,length_labels] at n
  let loc := fun ij : PairD => relevant refs p tag r scope js ij.1 ∧ relevant refs p tag r scope js ij.2
  letI := Classical.propDecidable
  refine ⟨xs.filter (fun ij => decide (loc ij)),Nat.le_trans (short ..) n,?_,?_⟩
  · intro w mem pass bad
    obtain ⟨i,j,a,b,no⟩ := conflict _ _ _ _ _ js v link w (good _ _ _ _ _ _ _ v shape w mem) bad
    have both : (ID w i,ID w j) ∈ square (Tags) :=
      BookJointChoice.bind_mem.mpr ⟨_,listed _ _ _ _ _ base js w mem i a,
        List.mem_map.mpr ⟨_,listed _ _ _ _ _ base js w mem j b,rfl⟩⟩
    obtain ⟨ij,g,block,locOK⟩ := h _ both ⟨(i,j),rejected _ _ _ _ _ w i j no,a,b⟩
    exact block w (own _ _ _ _ _ w i) (own _ _ _ _ _ w j)
      (pass ij (List.mem_filter.mpr ⟨g,decide_eq_true locOK⟩))
  exact fun ij b => of_decide_eq_true (List.mem_filter.mp b).2

end Obligations.Audit.BookOptionCover
