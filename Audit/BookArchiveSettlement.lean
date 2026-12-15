import Audit.BookArchiveRanges
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

open Versions
variable (src : I → Source P r) (fixed : I → Prop)
theorem producedSettlement (made : ∀ i, Produced B (src i)) :
    (∃ next, settlement src fixed next ∧ ∀ i, reissued B (src i) (next i)) ↔
      overlap src fixed ∧ sameParts src := by
  constructor
  · rintro ⟨_,h,_⟩
    exact necessary src fixed h
  rintro ⟨meet,bank⟩
  let value := fun k => (select_common src fixed meet k).choose
  let answer := fun i => value (courtRef (src i))
  have ok (i) : permitted src fixed i (answer i) :=
    (select_common src fixed meet _).choose_spec i rfl
  have pick (i) := reissueAllowed _ (made i) _ (ok i).1
  let next := fun i => (pick i).choose
  have frame (i) : Preserved (src i) (next i) := (pick i).choose_spec.2.1
  have val (i) : (next i).penalty = answer i := (pick i).choose_spec.2.2.1
  have keep (i) : (next i).penalty = (src i).penalty → next i = src i :=
    (pick i).choose_spec.2.2.2
  refine ⟨next,⟨frame,fun i f => keep i ((val i).trans ((ok i).2 f)),keep,?_⟩,
    fun i => (pick i).choose_spec.1⟩
  rw [simultaneous_revisions,court_frame src next frame,parts_frame src next frame]
  exact ⟨fun i j e => (val i).trans ((congrArg value e).trans (val j).symm),bank⟩

theorem producedLinked105 (made : ∀ i, Produced B (src i)) (edge : Portfolio.Links I)
    (scope : (I → Lawsuits String P) → Prop) (live : ∃ h, scope h) :
    (∃ next, settlement src fixed next ∧ (∀ i, reissued B (src i) (next i)) ∧
      JointlyRealizable (simultaneous105 (books next) edge scope (ties next))) ↔
      (overlap src fixed ∧ sameParts src) ∧ worldRanges (books src) edge scope := by
  constructor
  · rintro ⟨next,h,_,joint⟩
    rw [Versions.linked105 _ _ _ live,ranges_frame src next edge scope h.1] at joint
    exact ⟨necessary src fixed h,joint.2⟩
  rintro ⟨ok,ranges⟩
  obtain ⟨next,h,u⟩ := (producedSettlement src fixed made).mpr ok
  refine ⟨next,h,u,?_⟩
  rw [Versions.linked105 _ _ _ live,ranges_frame src next edge scope h.1]
  exact ⟨(simultaneous_revisions _).mp h.2.2.2,ranges⟩

end Obligations.Audit.BookFill.ArchiveIntake
