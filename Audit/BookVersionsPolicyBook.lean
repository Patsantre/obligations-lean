import Audit.BookVersionsPolicyWorld
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

theorem all_collections (P : Type) [DecidableEq P] (r : Profile) (rule : PolicyByFacts) :
    ∃ f, sound f ∧ ∀ (I : Type) (src : I → Source P r),
      (∀ i, reflects (src i) (byFacts rule)) → certifiedBy src f := by
  obtain ⟨f,law⟩ := total_policy P r rule
  exact ⟨f,law.1,fun _ src => certify src law⟩

theorem all_provisional (P : Type) [DecidableEq P] (r : Profile) :
    ∃ f, sound f ∧ ∀ (I : Type) (src : I → Source P r),
      (∀ i, provisionalSource (src i)) →
      ∃ next, settlement src (fun _ => False) next ∧ certifiedBy next f := by
  obtain ⟨f,soundness,all⟩ := all_collections P r (defaultPolicy P r)
  refine ⟨f,soundness,?_⟩
  intro I src valid
  let next := fun i => (choose_once (src i) (valid i)).choose
  have spec (i) := (choose_once (src i) (valid i)).choose_spec
  have certified := all I next (fun i => (spec i).2.1)
  have joint := law_implies_combined next ((certified_exact next).mpr ⟨f,soundness,certified⟩)
  exact ⟨next,⟨fun i => (spec i).1,fun _ bad => bad.elim,fun i => (spec i).2.2,joint⟩,certified⟩

theorem sarbash_provisional (P : Type) [DecidableEq P] :
    ∃ f, sound f ∧ ∀ (I : Type) (src : I → Source P sarbash),
      (∀ i, provisionalSource (src i)) →
      ∃ next, settlement src (fun _ => False) next ∧ certifiedBy next f :=
  all_provisional P sarbash

end Obligations.Audit.BookFill.Versions
