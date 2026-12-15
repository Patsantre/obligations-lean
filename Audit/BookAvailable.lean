import Audit.Untouched

namespace Obligations.Audit.BookAvailable
open Discharge PublicActRegister Untouched
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (b : Book String P) (k : Target String P) (cut seen : Moment)

theorem available (d : Duty String P)
    (found : b.findDuty k = .ok d) (clock : seen.before cut = false)
    (through : d.case.schedule.completeThrough.before cut = false)
    (rows : ∀ r ∈ b.records, r.target ≠ k)
    (pacts : ∀ p ∈ b.pacts, ∀ leg ∈ p.legs, leg.target ≠ k) :
    b.history k cut seen = .ok {d.case with schedule := {d.case.schedule with completeThrough := cut}} := by
  have none : b.records.filter (fun row => row.target == k && !cut.before row.when) = [] :=
    filtered _ _ (by intro r m; simp [rows r m])
  have legs (p : Pact String P) (m : p ∈ (b.pacts.filter (fun p => !cut.before p.effective)).eraseDups) :
      p.legs.eraseDups.filter (·.target == k) = [] := by
    have mem := (List.mem_filter.mp ((erase_members ..).mp m)).1
    exact filtered _ _ (fun l n => (beq_eq_false_iff_ne ..).mpr (pacts p mem l ((erase_members ..).mp n)))
  simp only [Book.history,found,Duty.readHistory,Duty.readRecordedHistory,none,ForIn.forIn,List.forIn,
    clock,through,Bool.false_eq_true,if_false,bind,Except.bind,Except.map]
  simp (disch := intro p m; simp only [legs p m,List.isEmpty,if_true,pure,Except.pure]) only
    [loop (xs := (b.pacts.filter (fun p => !cut.before p.effective)).eraseDups)]
  rfl

end Obligations.Audit.BookAvailable
