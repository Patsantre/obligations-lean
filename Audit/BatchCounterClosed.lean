import Audit.BatchCounterArchive

namespace Obligations.Audit.BatchCounterClosed
open BatchCounterArchive BatchCounterSeries BatchCounterBands BatchPayments
open BatchSetoffSeries (File Case)
open Discharge ConfirmedCoverage
open Subsidiary (Portion)
variable {P Q R : Type} [DecidableEq P]
variable (day : Nat) (k : Debt P) (rs : Records P) (vs : List (Posting P))

theorem membership (p : Portion) (eq : parts k rs = ((slices k vs).map Extent.part).reverse) :
    p ∈ slices k vs ↔ ∃ r ∈ rs, r.target = k ∧ r.extent = .part p := by
  constructor
  · intro mem
    have m := List.mem_map_of_mem Extent.part mem
    have e := congrArg List.reverse eq
    rw [List.reverse_reverse] at e
    rw [← e] at m
    obtain ⟨r,h,t⟩ := List.mem_map.mp (MoveDates.reverseMember m)
    obtain ⟨a,b⟩ := List.mem_filter.mp h
    exact ⟨r,a,by simpa using b,t⟩
  · rintro ⟨r,h,target,ext⟩
    have m : Extent.part p ∈ parts k rs :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨h,by simp [target]⟩,ext⟩
    rw [eq] at m
    obtain ⟨q,hq,e⟩ := List.mem_map.mp (MoveDates.reverseMember m)
    cases e
    exact hq

def addRows (b : Book String P) (newRows : Records P) :=
  {b with records := newRows ++ b.records}

theorem covered (b : Book String P) (d : Duty String P) (c : Delay.Case String P)
    (dates : dated day rs) (eq : parts k rs = ((slices k vs).map Extent.part).reverse)
    (found : (addRows b rs).findDuty k = .ok d)
    (read : (addRows b rs).history k ⟨day,0⟩ ⟨day,0⟩ = .ok c) :
    ∀ p ∈ slices k vs, p ∈ closed c ⟨day,0⟩ ⟨day,0⟩ := by
  intro p mem
  obtain ⟨r,m,target,ext⟩ := (membership k rs vs p eq).mp mem
  obtain ⟨id,q,yes⟩ := dates r m
  rw [target] at yes
  have same := yes
  simp [JournalRecords.posted,ext] at same
  have e : p = q := same.1.1.2
  subst q
  exact (JournalRecords.confirmed (addRows b rs) k _ _ id d c found read p r
    ((ChoiceLossBook.mem_append ..).mpr (.inl m)) yes).2

noncomputable def finalBook (f : File P Q R) (dir : Directory P) (hs : List (Instruction P)) :=
  (collect f dir [] 0 hs).map (addRows f.template.other)

theorem noMissing (f : File P Q R) (dir : Directory P) (a : Case P) (hs : List (Instruction P))
    (t : follows f dir a [] 0 hs vs) (le : ∀ v ∈ vs, v.row.day ≤ day) :
    ∃ b, finalBook f dir hs = some b ∧
      ∀ j d c, b.findDuty j = .ok d → b.history j ⟨day,0⟩ ⟨day,0⟩ = .ok c →
        (∀ p ∈ slices j vs, p ∈ closed c ⟨day,0⟩ ⟨day,0⟩) ∧
        ∀ old, JournalDelta.absent d.case.schedule.units old (closed c ⟨day,0⟩ ⟨day,0⟩)
          (slices j vs) = 0 := by
  obtain ⟨rows,done,dates,ps⟩ := archive f dir a [] 0 day hs vs t le
  rw [List.append_nil] at done
  refine ⟨addRows f.template.other rows,by simp [finalBook,done],?_⟩
  intro j d c found read
  have all := covered day j rows vs _ d c dates (ps j) found read
  refine ⟨all,fun old => ?_⟩
  rw [JournalDelta.absent,JournalDelta.tallyZero]
  intro u _
  cases h : JournalDelta.hit (slices j vs) u with
  | false => rfl
  | true =>
    obtain ⟨p,m,inside⟩ := List.any_eq_true.mp h
    have yes : JournalDelta.hit (closed c ⟨day,0⟩ ⟨day,0⟩) u = true :=
      List.any_eq_true.mpr ⟨p,all p m,inside⟩
    simp [yes]

end Obligations.Audit.BatchCounterClosed
