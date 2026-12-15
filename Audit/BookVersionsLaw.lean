import Audit.BookVersionsLawFrame
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

open CourtAwardRange
variable (src : I → Source P r) (fixed : I → Prop)

theorem court_common (all : ∀ i, anchored (src i)) (agree : bindingAgree src fixed) (k : Question) :
    ∃ x, ∀ i, courtFacts (src i) = k → permitted src fixed i x := by
  let J := {i : I // courtFacts (src i) = k}
  let b := fun i : J => (bounded src fixed i.val).choose
  have spec (i : J) (x) : permitted src fixed i.val x ↔ (b i).admits x :=
    (bounded src fixed i.val).choose_spec x
  have pairs (i j : J) : ∃ x, (b i).admits x ∧ (b j).admits x := by
    obtain ⟨x,p,q⟩ := compatible_award src fixed all agree i.val j.val (i.property.trans j.property.symm)
    exact ⟨x,(spec i x).mp p,(spec j x).mp q⟩
  obtain ⟨x,h⟩ := interval_intersection b pairs
  exact ⟨x,fun i e => (spec ⟨i,e⟩ x).mpr (h ⟨i,e⟩)⟩


def reconciled := ∃ next, settlement src fixed next ∧ oneLaw next

theorem single_law (all : ∀ i, anchored (src i))
    (build : ∀ i, ¬fixed i → (src i).court.terms.record = none → adjustable (src i)) :
    reconciled src fixed ↔ bindingAgree src fixed ∧ sharesAgree src := by
  constructor
  · rintro ⟨next,h,law⟩
    exact must_agree src fixed next h law
  rintro ⟨agree,bank⟩
  have can := flexible src fixed build
  let value := fun k => (court_common src fixed all agree k).choose
  let answer := fun i => value (courtFacts (src i))
  have ok (i) : permitted src fixed i (answer i) :=
    (court_common src fixed all agree _).choose_spec i rfl
  have choose (i) : ∃ t, Preserved (src i) t ∧ t.penalty = answer i ∧
      (t.penalty = (src i).penalty → t = src i) := by
    by_cases h : answer i = (src i).penalty
    · exact ⟨_,unchanged_frame _,h.symm,fun _ => rfl⟩
    obtain ⟨t,p,e⟩ := can i _ (ok i)
    exact ⟨t,p,e,fun a => (h (e.symm.trans a)).elim⟩
  let next := fun i => (choose i).choose
  have frame (i) : Preserved (src i) (next i) := (choose i).choose_spec.1
  have val (i) : (next i).penalty = answer i := (choose i).choose_spec.2.1
  have keep (i) : (next i).penalty = (src i).penalty → next i = src i :=
    (choose i).choose_spec.2.2

  have law : oneLaw next := (law_frame src next frame).mpr
    ⟨fun i j e => (val i).trans ((congrArg value e).trans (val j).symm),bank⟩
  exact ⟨next,⟨frame,fun i f => keep i ((val i).trans ((ok i).2 f)),keep,
    law_implies_combined next law⟩,law⟩

theorem open_cases (all : ∀ i, anchored (src i)) (build : ∀ i, adjustable (src i))
    (unfiled : ∀ i, (src i).court.terms.record = none)
    (unobserved : ∀ i, (src i).difference = none) :
    reconciled src (fun _ => False) := by
  apply (single_law src _ all (fun i _ _ => build i)).mpr
  exact ⟨fun i _ _ h => (h.elim id (fun e => e (unfiled i))).elim,
    fun i _ _ _ _ e => (Option.noConfusion ((unobserved i).symm.trans e))⟩

end Obligations.Audit.BookFill.Versions
