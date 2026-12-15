import Audit.JournalDelta

namespace Obligations.Audit.JournalRecords
open Discharge ConfirmedCoverage JournalDelta CoverageMultiplicity
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (b : Book String P) (k : Target String P) (cut seen : Moment) (id : String)

def posted (p : Portion) (x : Record String P) :=
  x.target == k && x.ground == .setoff id && x.extent == .part p &&
  !cut.before x.when && x.happened.atTime seen == some true

def check (entries : List Portion) :=
  entries.all fun p => b.records.any (posted k cut seen id p)

theorem confirmed (d : Duty String P) (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k cut seen = .ok c)
    (p : Portion) (x : Record String P) (m : x ∈ b.records)
    (h : posted k cut seen id p x = true) :
    p.hi ≤ c.schedule.units ∧ p ∈ closed c cut seen := by
  simp [posted] at h
  obtain ⟨⟨⟨⟨target,ground⟩,extent⟩,date⟩,yes⟩ := h
  obtain ⟨q,range,applied⟩ := b.history_records_confirmed k d cut seen c found read x m target date
  rw [extent] at range
  have within : p.hi ≤ d.case.schedule.units ∧ p = q := by
    simp only [Duty.range] at range
    split at range
    · contradiction
    rename_i ok
    simp [Delay.Case.whole] at ok
    cases range
    exact ⟨by omega,rfl⟩
  obtain ⟨size,rfl⟩ := within
  obtain ⟨e,mem,ref,_,time,part,_,proof⟩ := applied (by simp [ground,Ground.applies,yes,Delay.together])
  have frame := (b.history_preserves_facts k d cut seen c found read).2
  have same := congrArg (fun v : Delay.Case String P => v.schedule) frame
  dsimp only at same
  refine ⟨by rw [same]; exact size,(member c cut seen p).mpr ⟨e,mem,⟨?_,?_,proof⟩,part⟩⟩
  · rw [same]; exact ref
  simp [Delay.Side.reached,time,date]

theorem supported (d : Duty String P) (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k cut seen = .ok c)
    (entries : List Portion) (ok : check b k cut seen id entries = true) :
    ∀ p ∈ entries, p.hi ≤ c.schedule.units ∧ p ∈ closed c cut seen := by
  intro p m
  obtain ⟨x,n,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok p m)
  exact confirmed b k cut seen id d c found read p x n h

theorem losses (d : Duty String P) (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k cut seen = .ok c)
    (old entries : List Portion) (ok : check b k cut seen id entries = true) :
    loss c.schedule.units old (closed c cut seen) entries =
      excess c.schedule.units entries + priorOverlap c.schedule.units old entries := by
  have proof := supported b k cut seen id d c found read entries ok
  have beyondEq := (beyondZero c.schedule.units entries).mpr (fun p m _ => (proof p m).1)
  have miss : absent c.schedule.units old (closed c cut seen) entries = 0 := by
    rw [absent,tallyZero]
    intro u _
    cases h : hit entries u with
    | false => rfl
    | true =>
      obtain ⟨p,m,inside⟩ := List.any_eq_true.mp h
      have yes : hit (closed c cut seen) u = true :=
        List.any_eq_true.mpr ⟨p,(proof p m).2,inside⟩
      simp [yes]
  simp [loss,beyondEq,miss]

theorem unexplained (c : Delay.Case String P) (face : Nat) (old entries : List Portion) :
    0 < other face old (closed c cut seen) entries ↔
      ∃ e ∈ c.ends, c.confirmedAt cut seen .atEvent e ∧
        ∃ u, u < face ∧ e.part.has u = true ∧ hit old u = false ∧ hit entries u = false := by
  constructor
  · intro pos
    by_cases witness : ∃ e ∈ c.ends, c.confirmedAt cut seen .atEvent e ∧
        ∃ u, u < face ∧ e.part.has u = true ∧ hit old u = false ∧ hit entries u = false
    · exact witness
    have zero : other face old (closed c cut seen) entries = 0 := by
      rw [otherZero]
      intro u lt h
      obtain ⟨p,m,inside⟩ := List.any_eq_true.mp h
      obtain ⟨e,n,active,rfl⟩ := (member c cut seen p).mp m
      cases a : hit old u <;> cases b : hit entries u <;> simp
      exact witness ⟨e,n,active,u,lt,inside,a,b⟩
    omega
  rintro ⟨e,m,active,u,lt,inside,oldNo,entryNo⟩
  have yes : hit (closed c cut seen) u = true :=
    List.any_eq_true.mpr ⟨e.part,(member ..).mpr ⟨e,m,active,rfl⟩,inside⟩
  apply Nat.pos_of_ne_zero
  intro zero
  have bad := (otherZero ..).mp zero u lt yes
  simp [oldNo,entryNo] at bad

end Obligations.Audit.JournalRecords
