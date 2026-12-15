import Audit.BookFillWorkTests
namespace Obligations.Audit.BookRepairDefault
open BookFill BookFill.ChargeTests BookReadings PerformanceInKind
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local notation "B" => workBlock String
local notation "A" => workSource repair
local notation "H" => workSource hypotheticalRepair

theorem exclusion : ¬ (BookElection.hearing repair.file repair.hearing).BasisForCoercion :=
  fun h => h.2 ⟨.natureOfDuty,.inr rfl⟩

theorem hypotheticalBasis :
    (BookElection.hearing hypotheticalRepair.file hypotheticalRepair.hearing).BasisForCoercion :=
  ⟨⟨by decide,by change 8 < 12; decide⟩,fun ⟨_,bad⟩ => bad⟩

theorem allDays (r : CourtRecord (BookElection.hearing repair.file repair.hearing)) :
    r = .noInKindOrder ∧ ∀ day, r.accrued day = 0 := by
  cases r with
  | noInKindOrder => exact ⟨rfl,fun _ => rfl⟩
  | inKindOnly h | periodicAward h _ _ _ _ _ => exact False.elim (exclusion h.1)

variable (t : BookReadings.Terms) (p : Profile)
variable (a h : Block.values (workBlock String))

theorem unchanged (i : WorkKey) (court : i ≠ .court) (kept : i ≠ .retained) :
    Block.request t p B A i = Block.request t p B H i := by
  cases i <;> first | rfl | contradiction

theorem exactChange (ha : Block.solved t p B A a) (hh : Block.solved t p B H h) (i : WorkKey) :
    a i ≠ h i ↔ i = .court ∨ i = .retained := by
  constructor
  · intro different
    by_cases c : i = .court
    · exact .inl c
    by_cases k : i = .retained
    · exact .inr k
    have same := hh i
    rw [← unchanged t p i c k] at same
    exact False.elim (different (Block.cell_unique t p B A (work_valid repair t p repairOK) i (ha i) same))
  · have aw := (work_read repair t p a repairOK ha).2.2.2
    have hw := (work_read hypotheticalRepair t p h hypotheticalRepairOK hh).2.2.2
    rintro (rfl | rfl) eq
    · have zero : a .court = (0 : Nat) := aw.1
      have nine : h .court = (9 : Nat) := hw.1
      exact (by decide : (0 : Nat) ≠ 9) (zero.symm.trans (eq.trans nine))
    · let x := (BookElection.pair repair.file).substitute
      have kept := (hw.2.1 x).mpr ⟨rfl,hypotheticalBasis⟩
      rw [← eq] at kept
      exact exclusion ((aw.2.1 x).mp kept).2

theorem simultaneous :
    ∃ a h : Block.values (workBlock String), Block.solved t p B A a ∧
      Block.solved t p B H h ∧ ∀ i, a i ≠ h i ↔ i = .court ∨ i = .retained := by
  obtain ⟨a,ha⟩ := Block.exists_solution t p B A (work_valid repair t p repairOK)
  obtain ⟨h,hh⟩ := Block.exists_solution t p B H (work_valid hypotheticalRepair t p hypotheticalRepairOK)
  exact ⟨a,h,ha,hh,exactChange t p a h ha hh⟩

end Obligations.Audit.BookRepairDefault
