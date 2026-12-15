import Audit.BookSpectrumIntegration
namespace Obligations.Audit.BookSpectrum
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

open BookEliminate
local notation "Demand" => demand refs p tag r scope

def onFiles (xs : List (Subtype scope)) (ks : List (K × T)) (o : W) :=
  (∀ b ∈ xs, validAt refs p b.val r) ∧ partialArchive refs p tag r scope ks xs o

def onAll (ks : List (K × T)) (o : W) :=
  (Valid) ∧ attainable refs p tag r scope ks o

theorem without_prior_solution (ks : List (K × T)) :
    ∃ xs, ∀ o, onAll refs p tag r scope ks o ↔ onFiles refs p tag r scope xs ks o := by
  by_cases valid : Valid
  · obtain ⟨xs,a⟩ := histories refs p tag r scope valid ks
    exact ⟨xs,fun o => ⟨fun h => ⟨fun b _ => valid _ b.property,(a o).mp h.2⟩,
      fun h => ⟨valid,(a o).mpr h.2⟩⟩⟩
  have bad : ∃ b : Subtype scope, ¬validAt refs p b.val r := by
    apply Classical.byContradiction
    intro no
    exact valid (fun b h => Classical.byContradiction fun f => no ⟨⟨b,h⟩,f⟩)
  obtain ⟨b,g⟩ := bad
  exact ⟨[b],fun o => ⟨fun h => False.elim (valid h.1),
    fun h => False.elim (g (h.1 b (.head _)))⟩⟩

theorem finite_decision :
    ∃ xs : List (Subtype scope),
      uniform refs p tag r scope ↔
        (∀ b ∈ xs, validAt refs p b.val r) ∧
          ∃ w, ∀ b ∈ xs, ∀ i, answers refs p tag r b.val i w := by
  obtain ⟨xs,a⟩ := without_prior_solution refs p tag r scope []
  refine ⟨xs,?_⟩
  constructor
  · rintro ⟨v,w,g⟩
    exact ⟨fun b _ => v b.val b.property,w,fun b _ => g b.val b.property⟩
  rintro ⟨v,w,g⟩
  obtain ⟨h,y,_,f⟩ := (a w).mpr ⟨v,w,fun _ _ => rfl,g⟩
  exact ⟨h,y,f⟩

end Obligations.Audit.BookSpectrum
