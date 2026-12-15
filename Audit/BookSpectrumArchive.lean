import Audit.BookSpectrumProject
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

def address (q : K × T) : BookCoherence.Key refs p T := ⟨.inl q.1,q.2⟩

def agrees (ks : List (K × T)) (w o : W) :=
  same (ks.map (address refs p)) w o

def attainable (ks : List (K × T)) (o : W) :=
  ∃ w, agrees refs p ks w o ∧ ∀ b, scope b → ∀ i, answers refs p tag r b i w

def partialArchive (ks : List (K × T)) (xs : List (Subtype scope)) (o : W) :=
  ∃ w, agrees refs p ks w o ∧ ∀ b ∈ xs, ∀ i, answers refs p tag r b.val i w

theorem recover (v : Valid) (ks : List (K × T)) (o : W) :
    attainable refs p tag r scope ks o ↔
      whole (ks.map (address refs p)) (variants (Demand) (catalog refs p tag r scope v)) o := by
  constructor
  · rintro ⟨w,g,h⟩
    refine ⟨w,g,?_⟩
    rintro ⟨⟨b,i⟩,j⟩
    exact ((catalog refs p tag r scope v (b,i)).exact w).mp
      (forget _ _ _ _ _ _ _ (h _ b.property i)) j
  rintro ⟨w,g,h⟩
  refine ⟨BookCoherence.fill refs p w,?_,?_⟩
  · intro k m
    obtain ⟨q,a,rfl⟩ := List.mem_map.mp m
    exact g _ (List.mem_map.mpr ⟨q,a,rfl⟩)
  intro b m i
  apply restore _ _ _ _ _ (v _ m) _ _
  exact ((catalog refs p tag r scope v (⟨b,m⟩,i)).exact w).mpr
    (fun j => h ⟨(⟨b,m⟩,i),j⟩)

theorem histories (v : Valid) (ks : List (K × T)) :
    ∃ xs, ∀ o, attainable refs p tag r scope ks o ↔ partialArchive refs p tag r scope ks xs o := by
  obtain ⟨qs,g⟩ := finite_projection (ks.map (address refs p))
    (variants (Demand) (catalog refs p tag r scope v))
  refine ⟨qs.map (fun q => q.1.1),fun o => ?_⟩
  constructor
  · rintro ⟨w,a,h⟩
    exact ⟨w,a,fun b _ => h b.val b.property⟩
  rintro ⟨w,a,h⟩
  apply (recover _ _ _ _ _ v ks o).mpr
  apply (g o).mpr
  refine ⟨w,a,?_⟩
  rintro ⟨⟨b,i⟩,j⟩ m
  have hit : b ∈ qs.map (fun q => q.1.1) := List.mem_map.mpr ⟨⟨(b,i),j⟩,m,rfl⟩
  exact ((catalog refs p tag r scope v (b,i)).exact w).mp
    (forget _ _ _ _ _ _ _ (h b hit i)) j

theorem patterns (v : Valid) (ks : List (K × T)) :
    ∃ ps : List (Report (BookCoherence.Key refs p T) (Cell)), ∀ o,
      attainable refs p tag r scope ks o ↔ permits (ks.map (address refs p)) ps o := by
  let rows := variants (Demand) (catalog refs p tag r scope v)
  obtain ⟨qs,a⟩ := finite_projection (ks.map (address refs p)) rows
  obtain ⟨ps,g⟩ := finite_pattern (ks.map (address refs p)) rows qs
  exact ⟨ps,fun o => (recover _ _ _ _ _ v ks o).trans ((a o).trans (g o))⟩

theorem finite_scope (v : Valid) (ks : List (K × T)) :
    ∃ xs : List (Subtype scope), ∀ w,
      (∀ b ∈ xs, ∀ i, answers refs p tag r b.val i w) →
      ∃ y, agrees refs p ks y w ∧ ∀ b, scope b → ∀ i, answers refs p tag r b i y := by
  obtain ⟨xs,g⟩ := histories refs p tag r scope v ks
  exact ⟨xs,fun w h => (g w).mpr ⟨w,fun _ _ => rfl,h⟩⟩

end Obligations.Audit.BookSpectrum
