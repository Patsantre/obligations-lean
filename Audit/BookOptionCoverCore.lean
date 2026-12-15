import Audit.BookOptionCoverShield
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

local notation "IDT" => token refs p tag r scope js
local notation "Forbid" => forbidden refs p tag r scope

theorem core (inh : ∃ b, scope b) (on : Active) (v : Vld)
    (shape : proper refs p tag r scope js) (law : shield refs p tag r scope js) :
    ∃ qs : List (Req), qs.length ≤ js.length + 2 * ((Bound) * (Bound)) ∧
      (Cert ↔ ∃ w, portion refs p tag r scope qs w) := by
  obtain ⟨ys,bound,rep⟩ := BookBasis.chooseTests js
    (fun k q => variableAt refs scope q ∧ key q = k)
  obtain ⟨xs,n,h⟩ := BookBasis.chooseTests (square (Tags)) (Forbid)
  rw [squares,length_labels] at n
  refine ⟨ys ++ rows scope xs,by simp only [rows,List.length_append,List.length_map];omega,?_⟩
  constructor
  · intro cert
    obtain ⟨_,w,g⟩ := (BookGround.exact _ _ _ _ _ inh on).mp cert
    exact ⟨w,fun q _ => g _ q.1.property q.2⟩
  rintro ⟨w,g⟩
  have mem (k) (b : k ∈ js) : w k ∈ Menu k := by
    obtain ⟨q,m,f,rfl⟩ := rep _ b (shape _ b)
    exact included _ _ _ _ _ v on base w q f (g _ (List.mem_append_of_mem_left _ m))
  obtain ⟨u,m,e⟩ := @covers _ (Cell) (Classical.typeDecidableEq _) (Menu) (Std) js w mem
  have ok := good _ _ _ _ _ base js v shape u m
  have hit (q : Req) : matchesKey refs p w (IDT u q) := by
    unfold token
    split
    · rename_i rel
      unfold mark
      split
      · rename_i free
        exact (e _ (rel free)).symm
      trivial
    trivial
  apply (BookGround.exact _ _ _ _ _ inh on).mpr
  refine ⟨v,_,BookLocalGlobal.publishable _ _ _ _ _ u ok ?_⟩
  intro bad
  obtain ⟨i,j,no⟩ := prohibit _ _ _ _ _ js v law u ok bad
  have both : (IDT u i, IDT u j) ∈ square (Tags) :=
    BookJointChoice.bind_mem.mpr ⟨_,token_in _ _ _ _ _ base js u m i,
      List.mem_map.mpr ⟨_,token_in _ _ _ _ _ base js u m j,rfl⟩⟩
  obtain ⟨ij,b,reject⟩ := h _ both ⟨(i,j),no⟩
  exact reject w (hit i) (hit j)
    (g _ (List.mem_append_of_mem_right _ (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨ij,b,rfl⟩))))
    (g _ (List.mem_append_of_mem_right _ (List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨ij,b,rfl⟩))))

end Obligations.Audit.BookOptionCover
