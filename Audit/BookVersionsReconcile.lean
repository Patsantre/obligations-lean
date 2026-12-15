import Audit.BookVersionsFrame
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events CourtAwardRange

variable (src : I → Source P r) (fixed : I → Prop)

def available := ∀ i x, permitted src fixed i x →
  ∃ t, Preserved (src i) t ∧ t.penalty = x

def settlement (next : I → Source P r) :=
  (∀ i, Preserved (src i) (next i)) ∧
  (∀ i, fixed i → next i = src i) ∧
  (∀ i, (next i).penalty = (src i).penalty → next i = src i) ∧
  JointlyRealizable (combined next)

theorem necessary {next : I → Source P r} (h : settlement src fixed next) :
    overlap src fixed ∧ sameParts src := by
  obtain ⟨frame,keep,_,joint⟩ := h
  rw [simultaneous_revisions,court_frame src next frame,parts_frame src next frame] at joint
  have allowed (i) : permitted src fixed i (next i).penalty := by
    refine ⟨?_,fun f => congrArg Source.penalty (keep i f)⟩
    rw [← (frame i).court]
    exact (next i).allowed
  refine ⟨?_,joint.2⟩
  intro i j e
  exact ⟨_,allowed i,(joint.1 i j e).symm ▸ allowed j⟩

theorem reconcile (can : available src fixed) :
    (∃ next, settlement src fixed next) ↔ overlap src fixed ∧ sameParts src := by
  constructor
  · rintro ⟨next,h⟩
    exact necessary src fixed h
  rintro ⟨meet,bank⟩
  let value := fun k => (select_common src fixed meet k).choose
  let answer := fun i => value (courtRef (src i))
  have ok (i) : permitted src fixed i (answer i) :=
    (select_common src fixed meet _).choose_spec i rfl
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
  refine ⟨next,frame,fun i f => keep i ((val i).trans ((ok i).2 f)),keep,?_⟩
  rw [simultaneous_revisions,court_frame src next frame,parts_frame src next frame]
  exact ⟨fun i j e => (val i).trans ((congrArg value e).trans (val j).symm),bank⟩

end Obligations.Audit.BookFill.Versions
