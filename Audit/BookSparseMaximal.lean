import Audit.BookSparseProject
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

def feasible (s : Question → Prop) := unified rows (lock required s) base

theorem maximal (ok : sound base) (h : unified rows required base) :
    ∃ s, feasible rows required base s ∧
      ∀ t, (∀ q, s q → t q) → feasible rows required base t → ∀ q, t q → s q := by
  apply FiniteCharacter.maximalFamily (feasible rows required base)
  · obtain ⟨g,o,safe,keep,all⟩ := h
    exact ⟨g,o,safe,fun q m => keep q (m.resolve_right id),all⟩
  intro s liftFinite
  apply (finite_locks rows required base ok s).mpr
  intro ids
  obtain ⟨t,good,sub⟩ := liftFinite (relevant rows s ids)
    (fun q m => ((mem_relevant ..).mp m).2)
  exact restrict rows required base ok _ t ids (fun _ _ m => sub _ m)
    ((compact _ _ _ ok).mp good ids)

def saved (g : Question → Reply) (q : Question) := g q = base q

def minimalChange (g : Question → Reply) :=
  ∀ f o, sound f → (∀ i, agrees (rows i) f o) →
    (∀ q, saved base g q → saved base f q) → ∀ q, saved base f q → saved base g q

theorem optimal (ok : sound base) (h : unified rows required base) :
    ∃ g o, sound g ∧ (∀ q, required q → saved base g q) ∧
      (∀ i, agrees (rows i) g o) ∧ minimalChange rows base g := by
  obtain ⟨s,⟨g,o,safe,keep,all⟩,maximality⟩ := maximal rows required base ok h
  refine ⟨g,o,safe,fun q m => keep q (.inl m),fun i => all i trivial,?_⟩
  intro f out valid good better q kept
  have fit : feasible rows required base (saved base f) :=
    ⟨f,out,valid,fun a m => m.elim (fun r => better a (keep a (.inl r))) id,
      fun i _ => good i⟩
  exact keep q (.inr (maximality _ (fun a m => better a (keep a (.inr m))) fit q kept))

end Revision
end Obligations.Audit.BookFill.Sparse
