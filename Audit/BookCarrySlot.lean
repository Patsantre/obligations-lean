import Audit.BookCarrySheet
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]
open Paragraphs ParagraphSources RegistryIdentity BookSuretyPayment ParagraphFields
set_option maxHeartbeats 2000000

variable {r : Profile} (d : Identity.Case Id P r)
variable (e : Revision d)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "Z" => whole d.p e.out d.a d.b d.other d.cut d.day e.amount D
local notation "F" => BookColumns.book R W
local notation "G" => BookColumns.book R Z
local notation "A" => assess (stamp d.cut d.day ([] : Lawsuits Id P)) r
local notation "U" => index R (paragraph Tag.suit,())
local notation "N" => lo e.amount (summaryOf e.out d.cut d.day [])
local notation "E" => revise d e

theorem slot_reply (k : Slot R) (off : k ≠ U) (o : Full d.V) (x : Answer R F k)
    (ok : explains R F A o k x) :
    ∃ y : Answer R G k, explains R G A (setSurviving o N) k y ∧
      (⟨number R k,(G).args k,some y⟩ : Identity.Reply) = ⟨_,(F).args k,some x⟩ := by
  obtain ⟨_,⟨j,⟨⟩⟩,eq⟩ := k
  subst_vars
  let k := index R (j,())
  have moved := move_explanation d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r
    d.rows d.fixed o N [] [] k off x ok
  have fit := moved.2 (j,()) rfl
    (active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows j _)
  have old : presents d.terms ((W).source k) [] k.val.2.2.2.1 k.val.2.2.2.2 r
      (setSurviving o N) ⟨_,(F).args k,some x⟩ := ⟨x,moved.1,fit,rfl⟩
  have eq := same_row d.p d.out e.out d.a d.b d.other d.cut d.day d.amount e.amount
    d.terms d.rows k off
  rw [eq] at old
  obtain ⟨y,valid,report,keep⟩ := old
  have step (s : Slot R) (v : Answer R G s)
      (h : extendsReport (setSurviving o N) (((Z).source s).report v)) :
      ∀ i (same : index R i = s), (G).active i A = true →
        extendsReport (setSurviving o N) ((G).write i (same.symm ▸ v)) := by
    rintro i rfl _
    exact h
  exact ⟨y,⟨valid,step k y report⟩,keep⟩

end Obligations.Audit.BookFill.Sales.Timed
