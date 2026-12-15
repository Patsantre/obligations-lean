import Audit.BookDeriveArchive
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

structure Domain (A : Type) where
  items : List A
  full : ∀ x, x ∈ items

def every (d : Domain A) (p : A → Prop) (f : ∀ x, Decidable (p x)) : Decidable (∀ x, p x) := by
  letI := f
  apply decidable_of_iff (d.items.all (fun x => decide (p x)) = true)
  rw [List.all_eq_true]
  exact ⟨fun h x => of_decide_eq_true (h x (d.full x)),fun h x _ => decide_eq_true (h x)⟩

def anyOf (d : Domain A) (p : A → Prop) (f : ∀ x, Decidable (p x)) : Decidable (∃ x, p x) := by
  letI := f
  apply decidable_of_iff (d.items.any (fun x => decide (p x)) = true)
  rw [List.any_eq_true]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,of_decide_eq_true h⟩,fun ⟨x,h⟩ => ⟨x,d.full x,decide_eq_true h⟩⟩

def finiteStandards (h : ProperPerformanceConsistency.History I R T) (issues : Domain I) (rules : Domain R)
    (primary : ∀ i r, Decidable (h.standards.primary i r))
    (fallback : ∀ i r, Decidable (h.standards.supplementary i r))
    (meets : ∀ r, Decidable (h.standards.meets h.tender r)) : StandardsFacts h := by
  letI := primary
  letI := fallback
  letI := meets
  constructor
  · apply every issues
    intro i
    apply anyOf rules
    intro r
    infer_instance
  · apply every issues
    intro i
    apply every rules
    intro r
    letI := anyOf rules _ (primary i)
    unfold ProperPerformance.Standards.Governs
    infer_instance

end Obligations.Audit.BookDerive
