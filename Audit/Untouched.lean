import Audit.PublicActRegister
import Audit.BookCoverage

namespace Obligations.Audit.Untouched
open Discharge PublicActRegister
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (b : Book String P) (k : Target String P) (cut seen : Moment)

theorem filtered {α : Type} (xs : List α) (test : α → Bool)
    (no : ∀ x ∈ xs, test x = false) : xs.filter test = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.filter,no x (.head _),ih (fun y m => no y (.tail _ m))]

theorem loop {α β ε : Type} (f : α → β → Except ε (ForInStep β)) (xs : List α) (s : β)
    (skip : ∀ x ∈ xs, f x s = .ok (.yield s)) : List.forIn.loop f xs s = .ok s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn.loop,skip x (.head _)]
    exact ih (fun y m => skip y (.tail _ m))

theorem ends (d : Duty String P) (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k cut seen = .ok c)
    (rows : ∀ r ∈ b.records, r.target ≠ k)
    (pacts : ∀ p ∈ b.pacts, ∀ leg ∈ p.legs, leg.target ≠ k) : c.ends = d.case.ends := by
  have none : b.records.filter (fun row => row.target == k && !cut.before row.when) = [] :=
    filtered _ _ (by intro r m; simp [rows r m])
  have legs (p : Pact String P) (m : p ∈ (b.pacts.filter (fun p => !cut.before p.effective)).eraseDups) :
      p.legs.eraseDups.filter (·.target == k) = [] := by
    have mem := (List.mem_filter.mp ((erase_members ..).mp m)).1
    exact filtered _ _ (fun l n => (beq_eq_false_iff_ne ..).mpr (pacts p mem l ((erase_members ..).mp n)))
  simp only [Book.history,found,Duty.readHistory,Duty.readRecordedHistory,none,ForIn.forIn,List.forIn] at read
  cases h : seen.before cut <;> cases g : d.case.schedule.completeThrough.before cut <;>
    simp only [h,g,if_true,Bool.false_eq_true,if_false,bind,Except.bind,throw,MonadExceptOf.throw,Except.map] at read
  all_goals first | contradiction | skip
  simp (disch := intro p m; simp only [legs p m,List.isEmpty,if_true,pure,Except.pure]) only
    [loop (xs := (b.pacts.filter (fun p => !cut.before p.effective)).eraseDups)] at read
  have eq : {d.case with schedule := {d.case.schedule with completeThrough := cut}} = c :=
    Except.ok.inj read
  rw [← eq]

end Obligations.Audit.Untouched
