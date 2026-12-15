import Audit.ActPaymentModel

namespace Obligations.Audit.ActPaymentModel
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods
open CourtAwardParagraphs CourtArchiveRealization ActPayments
variable {K P I T : Type} [DecidableEq K] [DecidableEq P]

variable (a : Case K P I T) (ok : valid a) (out : Answers K I T)

theorem required_iff : (∀ i t n, required a i t n out) ↔ assembled a out := by
  have act (i : I) (t : T) := preserve (a.history.acts i) a.knownThrough
    (dates a i t).known ((ok.2 i).2 t).2
  constructor
  · intro all i
    refine ⟨?_,?_,fun t u => all i t (.reconcile u)⟩
    · intro t
      unfold view key events
      rw [act]
      exact all i t .award
    · intro t
      unfold view key events
      rw [act]
      exact all i t .posting
  · intro w i t n
    cases n with
    | award =>
      have e := (w i).1 t
      unfold view key events at e
      rw [act] at e
      exact e
    | posting =>
      have e := (w i).2.1 t
      unfold view key events at e
      rw [act] at e
      exact e
    | reconcile u => exact (w i).2.2 t u

theorem witness_iff :
    Witness (model K P I T) a out ↔ assembled a out := by
  rw [← required_iff a ok out]
  constructor
  · intro w i t n
    exact w.2 n (i,t) _ rfl
  · intro all
    refine ⟨same a out ((required_iff a ok out).mp all),?_⟩
    intro n c f h
    change f = required a c.1 c.2 n at h
    rw [h]
    exact all c.1 c.2 n

theorem joint : JointlyRealizable (model K P I T) := by
  intro b h
  have ok : valid b := h
  have each (i : I) : ∃ p : (Option K → Outcome) × (T → Option Amounts),
      Realization (b.history.src i) (events b i) (dates b i) p.1 p.2 := by
    obtain ⟨f,r,w⟩ := ActPayments.simultaneous _ _ _ (ok.2 i).1
    exact ⟨(f,r),w⟩
  obtain ⟨ans,w⟩ := Classical.axiomOfChoice each
  exact ⟨ans,(witness_iff b ok ans).mpr w⟩

theorem compatible : Compatible (model K P I T) := joint_implies_compatible _ joint

end Obligations.Audit.ActPaymentModel
