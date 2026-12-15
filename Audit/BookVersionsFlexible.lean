import Audit.BookVersionsReconcile
namespace Obligations.Audit.BookFill.Origin
open BookReadings
variable {Party : Type} [DecidableEq Party]
def adjustable {r : Profile} (s : Source Party r) :=
  ∀ y, BookSanctions.allowed s.court y → ∃ t, Versions.Preserved s t ∧ t.penalty = y


end Obligations.Audit.BookFill.Origin

namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events CourtAwardRange

variable (src : I → Source P r) (fixed : I → Prop)

theorem filed_unique (s : Source P r) (filed : s.court.terms.record ≠ none)
    (x) (allowed : BookSanctions.allowed s.court x) : x = s.penalty := by
  obtain ⟨n,e,p⟩ := readPenalty s filed
  obtain ⟨m,f,q⟩ := allowed.2.resolve_left filed
  exact q.trans ((congrArg some (Except.ok.inj (f.symm.trans e))).trans p.symm)

theorem respect_filed {next : I → Source P r} (h : settlement src fixed next)
    (i) (filed : (src i).court.terms.record ≠ none) : next i = src i := by
  apply h.2.2.1
  apply filed_unique _ filed
  rw [← (h.1 i).court]
  exact (next i).allowed

theorem flexible (can : ∀ i, ¬fixed i → (src i).court.terms.record = none → adjustable (src i)) :
    available src fixed := by
  intro i x ok
  by_cases f : fixed i
  · exact ⟨_,unchanged_frame _,(ok.2 f).symm⟩
  by_cases e : (src i).court.terms.record = none
  · exact can i f e x ok.1
  exact ⟨_,unchanged_frame _,(filed_unique _ e x ok.1).symm⟩

theorem all_archives (can : ∀ i, ¬fixed i → (src i).court.terms.record = none → adjustable (src i)) :
    (∃ next, settlement src fixed next ∧
      ∀ i, (src i).court.terms.record ≠ none → next i = src i) ↔
      overlap src fixed ∧ sameParts src := by
  constructor
  · rintro ⟨next,h,_⟩
    exact necessary _ _ h
  intro ok
  obtain ⟨next,h⟩ := (reconcile src fixed (flexible src fixed can)).mpr ok
  exact ⟨next,h,respect_filed _ _ h⟩

end Obligations.Audit.BookFill.Versions
