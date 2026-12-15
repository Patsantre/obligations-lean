import Audit.BookEliminateFamily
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

def demand (q : Req) : W → Prop := holds refs p tag r q.1.val q.2

local notation "L" => demand refs p tag r scope

noncomputable def catalog (v : Valid) (q : Req) : FiniteCharacter.Tests ((L) q) :=
  tests refs p tag r q.1.val (v _ q.1.property) q.2

theorem archive_lift (v : Valid) :
    uniform refs p tag r scope ↔ ∃ w, ∀ q, (L) q w := by
  constructor
  · rintro ⟨_,w,a⟩
    exact ⟨w,fun q => forget _ _ _ _ _ _ _ (a _ q.1.property q.2)⟩
  rintro ⟨w,h⟩
  exact ⟨v,fill refs p w,fun b hb i => restore _ _ _ _ _ (v b hb) _ _ (h (⟨b,hb⟩,i))⟩


theorem all_archives (v : Valid) (dec : ∀ k, DecidableEq ((Cell) k)) :
    uniform refs p tag r scope ↔ Nonempty (W) ∧
      ∀ qs : List (Sigma (fun j => (catalog refs p tag r scope v j).Index)), ∀ ks, @inspect _ (Cell) dec ks (List.map (variants (L) (catalog refs p tag r scope v)) qs) = true := by
  rw [archive_lift _ _ _ _ _ v]
  exact @family_exact _ (Cell) _ (L) (catalog refs p tag r scope v) dec

theorem finite_archive (v : Valid) (dec : ∀ k, DecidableEq ((Cell) k)) (qs : List (Sigma (fun j => (catalog refs p tag r scope v j).Index))) (rep : represents (L) (catalog refs p tag r scope v) qs)
    (ks) (enough : BookBasis.detects ((List.map (variants (L) (catalog refs p tag r scope v)) qs).bind id) ks) :
    uniform refs p tag r scope ↔ Nonempty (W) ∧ @inspect _ (Cell) dec ks (List.map (variants (L) (catalog refs p tag r scope v)) qs) = true := by
  rw [archive_lift _ _ _ _ _ v]
  exact @finite_cover _ (Cell) _ (L) (catalog refs p tag r scope v) dec qs rep ks enough

theorem incompatible (v : Valid) (dec : ∀ k, DecidableEq ((Cell) k)) (full : Nonempty (W)) :
    ¬uniform refs p tag r scope ↔ ∃ qs : List (Sigma (fun j => (catalog refs p tag r scope v j).Index)), ∃ ks : List (BookCoherence.Key refs p T),
      let rows := List.map (variants (L) (catalog refs p tag r scope v)) qs
      let n := (rows.bind id).length
      ks.length ≤ n*n ∧ BookBasis.detects (rows.bind id) ks ∧ @inspect _ (Cell) dec ks rows = false := by
  rw [archive_lift _ _ _ _ _ v]
  exact @obstruction _ (Cell) _ (L) (catalog refs p tag r scope v) dec full

end Obligations.Audit.BookEliminate
