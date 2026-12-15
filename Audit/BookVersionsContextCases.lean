import Audit.BookVersionsContextLaw
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment


theorem context_plain (rule : PolicyByFacts) (q : Question) (a : q.q ≠ relief) (b : q.q ≠ bank20) :
    contextOf rule q = .plain := by
  simp [contextOf,a,b]

theorem context_independent (law : Law) (left right : PolicyByFacts) (q : Question)
    (a : q.q ≠ relief) (b : q.q ≠ bank20) :
    applyContext law left q = applyContext law right q := by
  simp only [applyContext,context_plain _ q a b]

theorem available_context (s : Source P r) : ∃ rule, reflects s (byFacts rule) := by
  obtain ⟨v,⟨l,u⟩,eq⟩ := individually (fun _ : Unit => s) ()
  change BookBankGap.lo (docs s).bank ≤ v at l
  change v ≤ BookBankGap.hi (docs s).bank at u
  refine ⟨⟨fun _ => s.penalty,fun _ => v⟩,rfl,?_⟩
  intro n hit
  simp only [share,byFacts,Nat.max_eq_right l,Nat.min_eq_right u]
  exact eq n hit

def coversSources (P : Type) [DecidableEq P] (r : Profile) (law : Law) :=
  common P r law ∧
  (∀ s : Source P r, ∃ rule, reflects s (byFacts rule)) ∧
  ∀ (I : Type) (src : I → Source P r) (rule : PolicyByFacts),
    (∀ i, reflects (src i) (byFacts rule)) → certifiedBy src (applyContext law rule)

theorem covered_by_common {law : Law} (h : common P r law) : coversSources P r law :=
  ⟨h,available_context,fun _ src rule reflected => certify src (h.2 rule) reflected⟩

theorem contextual105 (P : Type) [DecidableEq P] :
    ∃ law, coversSources P sarbash law := by
  obtain ⟨law,h⟩ := common_law P sarbash
  exact ⟨law,covered_by_common h⟩

end Obligations.Audit.BookFill.Versions
