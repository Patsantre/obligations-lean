import Audit.LedgerRow
namespace Obligations.Audit.LedgerRows
open Discharge LedgerInsert LedgerRow
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (d : Duty String P) (k : Target String P) (t : Moment) (q : Portion)

theorem read (b : Book String P) (rows selected todo : List (Record String P))
    (s : HistoryFrom d.case t) (all) (out) (run : d.readRows b k t rows selected todo s all = .ok out) :
    recorded d.case.schedule.ref t q out.val.val ↔ recorded d.case.schedule.ref t q s.val ∨
      ∃ x ∈ todo, effect d k t q b x := by
  induction todo generalizing s with
  | nil => rw [Duty.readRows] at run; cases run; simp
  | cons x xs ih =>
    rw [Duty.readRows] at run
    obtain ⟨step,h,rest⟩ := (LedgerInsert.seq ..).mp run
    rw [ih _ _ rest]
    change (recorded d.case.schedule.ref t q step.val.val ∨ _) ↔ _
    rw [LedgerRow.read d k t q b rows x s.val _ _ h]
    simp [or_assoc]

end Obligations.Audit.LedgerRows
