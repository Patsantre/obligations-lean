import Audit.BookEliminateArchive
namespace Obligations.Audit.BookEliminate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookCoherence
set_option quotPrecheck false
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I
local notation "Valid" => ∀ b, scope b → validAt refs p b r
local notation "Cell" => fun k : BookCoherence.Key refs p T => IdentityCompact.Cell refs D (Sigma.fst k)

def screened :=
  ∃ v : Valid, Nonempty (W) ∧
    ∀ (dec : ∀ k, DecidableEq ((Cell) k))
      (qs : List (Sigma (fun j => (catalog refs p tag r scope v j).Index))) ks,
      @inspect _ (Cell) dec ks (qs.map (variants (demand refs p tag r scope)
        (catalog refs p tag r scope v))) = true

theorem screen_exact :
    screened refs p tag r scope ↔ uniform refs p tag r scope := by
  constructor
  · rintro ⟨v,o,h⟩
    let dec : ∀ k, DecidableEq ((Cell) k) := fun _ => Classical.typeDecidableEq _
    exact (all_archives _ _ _ _ _ v dec).mpr ⟨o,h dec⟩
  intro g
  let dec : ∀ k, DecidableEq ((Cell) k) := fun _ => Classical.typeDecidableEq _
  refine ⟨g.1,((all_archives _ _ _ _ _ g.1 dec).mp g).1,fun d => ?_⟩
  exact ((all_archives _ _ _ _ _ g.1 d).mp g).2

end Obligations.Audit.BookEliminate
