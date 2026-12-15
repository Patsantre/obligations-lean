import Audit.ActPaymentJoint

namespace Obligations.Audit.ActPaymentModel
open Consistency Composition ArchiveCalendar ArchiveChanges ArchivePeriods
open CourtAwardParagraphs CourtArchiveRealization ActPayments
variable {K P I T : Type} [DecidableEq K] [DecidableEq P]

variable (a : Case K P I T) (ok : valid a) (claims : I → T → ArchiveStatements.Claim)

def matchesAll (out : Answers K I T) := ∀ i t,
  let d := dates a i t
  let x := result a i t out
  claims i t x.choice (x.balances d.cut d.known)

theorem exact :
    (∃ out, Witness (model K P I T) a out ∧ matchesAll a claims out) ↔
      ∀ i, ArchivePeriods.Joint (a.history.src i) (events a i) (dates a i) (claims i) := by
  have eq (i : I) (t : T) : key (events a i) (dates a i t).known =
      key (a.history.acts i) (dates a i t).known := by
    unfold key events
    rw [preserve _ _ _ ((ok.2 i).2 t).2]
  constructor
  · rintro ⟨out,w,h⟩ i
    refine ⟨(out i).1,((witness_iff a ok out).mp w i).1,?_⟩
    intro t
    dsimp only; rw [eq]
    exact h i t
  · intro j
    have each (i : I) := (ActPayments.joint_iff _ _ _ (ok.2 i).1 _).mpr (j i)
    let out : Answers K I T := fun i => ((each i).choose,(each i).choose_spec.choose)
    refine ⟨out,(witness_iff a ok out).mpr (fun i => (each i).choose_spec.choose_spec.1),?_⟩
    intro i t
    have h := (each i).choose_spec.choose_spec.2 t
    dsimp only at h; rw [eq] at h
    exact h

theorem missing (out : Answers K I T) (w : Witness (model K P I T) a out)
    (i : I) (t : T) (g : (model K P I T).gap a (i,t)) :
    (result a i t out).choice = none ∧ (out i).2 t = none ∧
      ∀ k, ledger ((out i).2 t) k = none := by
  have all := (required_iff a ok out).mpr ((witness_iff a ok out).mp w)
  have allow : (courtRange (a.history.src i).hearing).admits (result a i t out).choice :=
    (show AtDate _ _ _ from all i t .award).1
  change (courtRange (a.history.src i).hearing).admits none at g
  have eq : (result a i t out).choice = none := by
    cases e : courtRange (a.history.src i).hearing <;> cases f : (result a i t out).choice <;>
      simp [e,f,CourtAwardRange.Awards.admits] at allow g ⊢
  have row : validRow (file a i t) (dates a i t) (result a i t out) ((out i).2 t) := all i t .posting
  have p := row.1
  rw [eq,extract] at p
  rw [← Except.ok.inj p]
  exact ⟨eq,rfl,fun _ => rfl⟩

end Obligations.Audit.ActPaymentModel
