import Audit.BookVersionsAllFacts
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

def courtFacts (s : Source P r) := query s.book [] relief

def anchored (s : Source P r) := courtFacts s =
  ⟨relief,PUnit.unit,(BookSanctions.hearing s.court).assessment⟩

theorem transfer_award {s t : Source P r} (a : anchored s) (b : anchored t)
    (e : courtFacts s = courtFacts t) (free : s.court.terms.record = none) :
    BookSanctions.allowed s.court t.penalty := by
  have inj (x y : Assessment PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading)
      (h : (⟨relief,PUnit.unit,x⟩ : Question) = ⟨relief,PUnit.unit,y⟩) : x = y := by
    injection h
  have same := inj _ _ (a.symm.trans (e.trans b))
  exact ⟨by rw [same]; exact t.allowed.1,.inl free⟩

variable (src : I → Source P r) (fixed : I → Prop)

def binding (i : I) := fixed i ∨ (src i).court.terms.record ≠ none

def bindingAgree := ∀ i j, courtFacts (src i) = courtFacts (src j) →
  binding src fixed i → binding src fixed j → (src i).penalty = (src j).penalty

theorem compatible_award (all : ∀ i, anchored (src i)) (agree : bindingAgree src fixed)
    (i j) (e : courtFacts (src i) = courtFacts (src j)) :
    ∃ x, permitted src fixed i x ∧ permitted src fixed j x := by
  have free (k) (h : ¬binding src fixed k) (l) (eq : courtFacts (src k) = courtFacts (src l)) :
      permitted src fixed k (src l).penalty :=
    ⟨transfer_award (all k) (all l) eq (Classical.byContradiction (fun n => h (.inr n))),
      fun f => (h (.inl f)).elim⟩
  by_cases a : binding src fixed i
  · by_cases b : binding src fixed j
    · exact ⟨_,permits_old src fixed i,(agree i j e a b).symm ▸ permits_old src fixed j⟩
    exact ⟨_,permits_old src fixed i,free j b i e.symm⟩
  exact ⟨_,free i a j e,permits_old src fixed j⟩

end Obligations.Audit.BookFill.Versions
