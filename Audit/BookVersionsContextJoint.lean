import Audit.BookVersionsContextCases
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment


namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

def usingLaw (law : Law) :=
  ∃ (next : D → Source P r) (rule : PolicyByFacts),
    sound (applyContext law rule) ∧
    (∀ i, retains src lock i (next i) ∧ reflects (next i) (byFacts rule)) ∧
    ∀ (I : Type) (use : I → D),
      settlement (src ∘ use) (lock ∘ use) (next ∘ use) ∧
      certifiedBy (next ∘ use) (applyContext law rule)

theorem using_exact (data : ready src lock) {law : Law} (h : coversSources P r law) :
    usingLaw src lock law ↔ uniform src lock := by
  constructor
  · rintro ⟨next,rule,soundness,kept,all⟩
    exact ⟨next,_,soundness,fun i => (kept i).1,all⟩
  intro valid
  obtain ⟨court,bank⟩ := (Catalog.exact src lock data).mp valid
  let next := fun i => (realize src lock data court bank i).choose
  have spec (i) := (realize src lock data court bank i).choose_spec
  let rule := derive src lock
  have good := (h.1.2 rule).1
  refine ⟨next,rule,good,spec,?_⟩
  intro I use
  have cert := h.2.2 I (next ∘ use) rule (fun i => (spec (use i)).2)
  have joint := law_implies_combined _ ((certified_exact _).mpr ⟨_,good,cert⟩)
  exact ⟨⟨fun i => (spec (use i)).1.1,fun i b => (spec (use i)).1.2.1 (.inl b),
    fun i => (spec (use i)).1.2.2,joint⟩,cert⟩

theorem single_law (P : Type) [DecidableEq P] (r : Profile) :
    ∃ law, coversSources P r law ∧
      ∀ (J : Type 1) (xs : J → Source P r) (fixed : J → Prop), ready xs fixed →
      (usingLaw xs fixed law ↔ uniform xs fixed) := by
  obtain ⟨law,h⟩ := common_law P r
  exact ⟨law,covered_by_common h,fun _ _ _ a => using_exact _ _ a (covered_by_common h)⟩

end Catalog

end Obligations.Audit.BookFill.Versions
