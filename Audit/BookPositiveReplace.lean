import Audit.BookPositiveCheck
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

structure File (P : Type) where
  book : Discharge.Book String P
  notice : Setoff.Notice P
  result : AssignedSetoff.Result P

def applyFile (z : Desk.Form P B) (a : File P) : Desk.Form P B :=
  {z with fin := {z.fin with book := a.book, notice := a.notice, assignment := a.result}}

theorem common (z : Desk.Form P B) (a : File P) (hold : Bool) :
    summarize (applyFile z a) hold = summarize z hold := by
  unfold summarize Desk.readForm
  simp only [applyFile]
  cases Desk.assemble z.till with
  | none => rfl
  | some till =>
    cases h : Desk.deskTest till z.q <;> simp only [h,Bool.false_eq_true,if_false,if_true]
    unfold Intake.decode
    dsimp only [PacketData.replaceTill]
    cases z.bank.read <;> rfl

variable {I K L : Type} (zs : I → Desk.Form P B) (held : I → Bool)
  (keys : I → K) (files : I → Evidence P T)

theorem replace_iff (old : archive zs held keys files)
    (changes : I → File P) (key : I → L) (docs : I → Evidence P T) :
    archive (fun i => applyFile (zs i) (changes i)) held key docs ↔
      (∀ i, inspect (applyFile (zs i) (changes i)).fin (docs i) = none) ∧
      (∀ i j, key i = key j → (changes i).result = (changes j).result) := by
  have same : (fun i => summarize (applyFile (zs i) (changes i)) (held i)) =
      (fun i => summarize (zs i) (held i)) := funext fun i => common _ _ _
  rw [consistent_iff,conditions,same,index_exact]
  simp only [supported_exact]
  exact and_iff_right ((consistent_iff ..).mp old).1
end Obligations.Audit.BookPositive
