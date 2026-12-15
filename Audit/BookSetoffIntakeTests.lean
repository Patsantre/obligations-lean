import Audit.BookSetoffIntakeWorld
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

open Examples
open BookCashTests (d cash a)
open BookCashRaceTests (reg)
open BookCashOffsetTests (expired primary barred)

def evidence : Evidence String Unit :=
  ⟨BookCash.denominated d cash a (reg 300),expired.basis,(reg 300).evidence.awareness,expired.early⟩

abbrev Idx := Nat × Bool
def replace (z : Desk.Form P B) (o : AssignedSetoff.Result P) : Desk.Form P B :=
  {z with fin := {z.fin with assignment := o}}

theorem blind (z : Desk.Form P B) (o : AssignedSetoff.Result P) (hold : Bool) :
    Desk.summarize (replace z o) hold sarbash = Desk.summarize z hold sarbash := by
  unfold Desk.summarize Desk.readForm
  simp only [replace]
  cases Desk.assemble z.till with
  | none => rfl
  | some till =>
    cases e : Desk.deskTest till z.q <;> simp only [e,Bool.false_eq_true,if_false,if_true]
    unfold Intake.decode
    dsimp only [PacketData.replaceTill]
    cases z.bank.read <;> rfl

theorem any_import (out : Idx → AssignedSetoff.Result String) :
    Desk.solution (fun i => replace (paperwork i) (out i)) (locked false) sarbash := by
  rw [Desk.criterion]
  have eq : (fun i => Desk.summarize (replace (paperwork i) (out i)) (locked false i) sarbash) =
      (fun i => Desk.summarize (paperwork i) (locked false i) sarbash) := funext fun i => blind _ _ _
  rw [eq]
  exact (Desk.criterion _ _ _).mp original_series

def version (_ : Idx) := "case-1/offset/v1"
def attached (_ : Idx) := evidence

theorem original (i : Idx) : supported (paperwork i).fin evidence := by
  rw [← supported_exact,exact_check]
  have eq : (paperwork i).fin = ChargeTests.finish true true true true .deathFirst := by
    rcases i with ⟨n,b⟩
    cases b <;> rfl
  rw [eq]
  exact ⟨⟨BookCashRaceTests.t,rfl,rfl⟩,(BookSetoffNotice.source true true true true .deathFirst).1.2.2.2⟩

theorem infinite105 : solution paperwork (locked false) version attached := by
  refine ⟨original_series,original,(index_exact _ _).mpr ?_⟩
  rintro ⟨n,b⟩ ⟨m,c⟩ _
  cases b <;> cases c <;> rfl

def swapped (i : Idx) := replace (paperwork i) primary

theorem mismatch :
    Desk.solution swapped (locked false) sarbash ∧ primary.applied = barred.applied ∧
    ¬solution swapped (locked false) version attached := by
  refine ⟨any_import (fun _ => primary),rfl,?_⟩
  intro accepted
  have bad := (identity _ _ (accepted.2.1 (15,false))).1
  exact (BookSetoffNotice.source true true true true .deathFirst).2.1 bad
end Obligations.Audit.BookSetoffIntake
