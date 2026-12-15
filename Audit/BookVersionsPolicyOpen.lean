import Audit.BookVersionsPolicyTotal
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

noncomputable def defaultPolicy (P : Type) [DecidableEq P] (r : Profile) : PolicyByFacts :=
  letI : ∀ k, Decidable (∃ t : Source P r, anchored t ∧ courtFacts t = k) :=
    fun _ => Classical.propDecidable _
  ⟨fun k => if h : ∃ t : Source P r, anchored t ∧ courtFacts t = k then h.choose.penalty
            else none,fun _ => 0⟩

def provisionalSource (s : Source P r) :=
  anchored s ∧ adjustable s ∧ s.court.terms.record = none ∧ s.difference = none

local notation "R" => byFacts (P := P) (defaultPolicy P r)

theorem choose_once (s : Source P r) (ok : provisionalSource s) :
    ∃ t, Preserved s t ∧ reflects t R ∧ (t.penalty = s.penalty → t = s) := by
  obtain ⟨a,build,openCourt,openBank⟩ := ok
  have someSource : ∃ t : Source P r, anchored t ∧ courtFacts t = courtFacts s := ⟨s,a,rfl⟩
  let chosen := someSource.choose
  have valid := transfer_award a someSource.choose_spec.1 someSource.choose_spec.2.symm openCourt
  have existsNew : ∃ t, Preserved s t ∧ t.penalty = chosen.penalty ∧
      (t.penalty = s.penalty → t = s) := by
    by_cases h : chosen.penalty = s.penalty
    · exact ⟨_,unchanged_frame _,h.symm,fun _ => rfl⟩
    obtain ⟨t,frame,e⟩ := build _ valid
    exact ⟨t,frame,e,fun p => (h (e.symm.trans p)).elim⟩
  obtain ⟨t,frame,e,keep⟩ := existsNew
  refine ⟨t,frame,⟨?_,?_⟩,keep⟩
  · rw [frame.ref,e]
    change chosen.penalty = (defaultPolicy P r).court (courtFacts s)
    simp only [defaultPolicy,dif_pos someSource]
  intro n eq
  rw [frame.observed,openBank] at eq
  contradiction

theorem before_any_cases (P : Type) [DecidableEq P] (r : Profile) :
    ∃ f, servesPolicy P r (defaultPolicy P r) f ∧
      ∀ s : Source P r, provisionalSource s →
        ∃ t, Preserved s t ∧ reflects t (byFacts (defaultPolicy P r)) ∧
          (t.penalty = s.penalty → t = s) := by
  obtain ⟨f,h⟩ := total_policy P r (defaultPolicy P r)
  exact ⟨f,h,choose_once⟩

end Obligations.Audit.BookFill.Versions
