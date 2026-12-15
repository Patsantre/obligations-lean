import Audit.DatedApplications

namespace Obligations.Audit.DatedRegistry
open Consistency Composition ParagraphSources Paragraphs
open Surety (Moment)
variable {I H R O : Type} (apps : Applications I H R O) (date : I → Moment)
  (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)

/-- У каждого применения остаются его дата и ссылка на исходный параграф.
Общая дата осведомлённости берётся из дела. -/
def group (p : Paragraph) : Family.Part H R O :=
  let rows := fun i : {i // apps.number i = p} => apps.datedPart date i.val
  { Family.part (Family.model rows (fun _ => True) (fun _ _ => True)) Projection.identity id with
    applies := fun a => ∃ i, apps.number i = p ∧ (apps.part i).applies a }

def model := Family.model (group apps date)
  (apps.dated date domain possible).admissible possible

variable (a : Assessment H R) (o : O)

theorem exact : Witness (model apps date domain possible) a o ↔
    Witness (apps.dated date domain possible) a o := by
  unfold model
  rw [Family.witness_iff,Applications.dated_iff]
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun i active => ?_⟩
    have row := all (apps.number i) ⟨i,rfl,active⟩
    exact ((Family.witness_iff ..).mp row).2 ⟨i,rfl⟩ active
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun p _ => ?_⟩
    exact (Family.witness_iff ..).mpr ⟨trivial,fun i h => all i.val h⟩

theorem gap (i : I) (c : (apps.part i).Claim) :
    (model apps date domain possible).gap a ⟨apps.number i,⟨⟨i,rfl⟩,c⟩⟩ ↔
      (apps.part i).applies a ∧ (apps.part i).localModel.gap (apps.atDate date i a) c := by
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨i,rfl,h.1⟩,h⟩

theorem joint : JointlyRealizable (model apps date domain possible) ↔
    JointlyRealizable (apps.dated date domain possible) := by
  constructor <;> intro j x valid <;> obtain ⟨y,h⟩ := j x valid
  · exact ⟨y,(exact ..).mp h⟩
  · exact ⟨y,(exact ..).mpr h⟩

end Obligations.Audit.DatedRegistry
