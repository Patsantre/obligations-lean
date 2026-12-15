import Audit.BookVersionsCatalogApply
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

def uniform :=
  ∃ (next : D → Source P r) (f : Question → Reply),
    sound f ∧ (∀ i, retains src lock i (next i)) ∧
    ∀ (I : Type) (use : I → D),
      settlement (src ∘ use) (lock ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) f

def pairsOK := ∀ use : Bool → D, reconciled (src ∘ use) (lock ∘ use)

theorem restrict_pairs (h : uniform src lock) : pairsOK src lock := by
  obtain ⟨next,f,soundness,_,all⟩ := h
  intro use
  obtain ⟨keep,valid⟩ := all Bool use
  exact ⟨_,keep,(certified_exact _).mpr ⟨f,soundness,valid⟩⟩

theorem extract (h : pairsOK src lock) : courtroom src lock ∧ banking src := by
  have two (i j : D) :=
    let use := fun b : Bool => if b then j else i
    show bindingAgree (src ∘ use) (lock ∘ use) ∧ sharesAgree (src ∘ use) from by
      obtain ⟨next,keep,law⟩ := h use
      exact must_agree _ _ next keep law
  exact ⟨fun i j => (two i j).1 false true,fun i j => (two i j).2 false true⟩

theorem synthesize (data : ready src lock) (court : courtroom src lock) (bank : banking src) :
    uniform src lock := by
  obtain ⟨f,good,all⟩ := all_collections P r (derive src lock)
  let next := fun i => (realize src lock data court bank i).choose
  have spec (i) := (realize src lock data court bank i).choose_spec
  refine ⟨next,f,good,fun i => (spec i).1,?_⟩
  intro I use
  have cert := all I (next ∘ use) (fun i => (spec (use i)).2)
  have joint := law_implies_combined _ ((certified_exact _).mpr ⟨f,good,cert⟩)
  exact ⟨⟨fun i => (spec (use i)).1.1,fun i b => (spec (use i)).1.2.1 (.inl b),
    fun i => (spec (use i)).1.2.2,joint⟩,cert⟩

theorem exact (data : ready src lock) :
    uniform src lock ↔ courtroom src lock ∧ banking src :=
  ⟨fun h => extract src lock (restrict_pairs src lock h),fun h => synthesize src lock data h.1 h.2⟩

theorem pair_test (data : ready src lock) : uniform src lock ↔ pairsOK src lock :=
  ⟨restrict_pairs src lock,fun h => (exact src lock data).mpr (extract src lock h)⟩

end Catalog

end Obligations.Audit.BookFill.Versions
