import Audit.BatchCounterClosed

namespace Obligations.Audit.BatchCounterBalance
open BatchCounterClosed BatchCounterSeries BatchCounterBands BatchPayments
open BatchSetoffSeries (File Case)
open Discharge ConfirmedCoverage JournalDelta CoverageMultiplicity PortionPartitionConsistency
open Subsidiary (Portion)
open BatchCounterDelta (observation)
variable {P Q R : Type} [DecidableEq P]

theorem exchange (n : Nat) (old final : List Portion) :
    net n old + BookGrowth.added n old final = net n final + BookGrowth.added n final old := by
  simp only [BookGrowth.added,net,covered_exact,Nat.sub_zero]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unitSum,Nat.zero_add]
    cases old.any (·.has n) <;> cases final.any (·.has n) <;> simp only [Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,if_true,Bool.false_eq_true,if_false] <;> omega

variable (f : File P Q R) (dir : Directory P) (a : Case P)
  (hs : List (Instruction P)) (vs : List (Posting P)) (day : Nat)

theorem balance (t : follows f dir a [] 0 hs vs) (ok : acceptable f vs)
    (le : ∀ v ∈ vs, v.row.day ≤ day) :
    ∃ b, finalBook f dir hs = some b ∧
    ∀ k ∈ vs.map Posting.target, ∀ d c₀ c₁ n₀ n₁,
      Plain d.case ⟨day,0⟩ →
      observation k d ⟨day,0⟩ ⟨day,0⟩ f.template.other c₀ n₀ →
      observation k d ⟨day,0⟩ ⟨day,0⟩ b c₁ n₁ →
      let face := d.case.schedule.units
      let old := closed c₀ ⟨day,0⟩ ⟨day,0⟩
      let final := closed c₁ ⟨day,0⟩ ⟨day,0⟩
      let entries := slices k vs
      n₁ + charge k vs + other face old final entries =
        n₀ + priorOverlap face old entries + BookGrowth.added face final old := by
  obtain ⟨b,done,all⟩ := noMissing day vs f dir a hs t le
  refine ⟨b,done,?_⟩
  intro k mem d c₀ c₁ n₀ n₁ plain before after
  dsimp only
  have clock : Surety.Moment.before ⟨day,0⟩ ⟨day,0⟩ = false := by simp [Surety.Moment.before]
  have first := BatchCounterDelta.size k d _ _ _ c₀ n₀ clock plain before
  have last := BatchCounterDelta.size k d _ _ _ c₁ n₁ clock plain after
  have miss := (all k d c₁ after.1 after.2.1).2 (closed c₀ ⟨day,0⟩ ⟨day,0⟩)
  have size : nominal f k = d.case.schedule.units := by simp [nominal,before.1,Except.toOption]
  have same := (BatchCounterBook.verified f vs ok).2.2.1 k mem
  rw [size] at same
  have delta := difference d.case.schedule.units (closed c₀ ⟨day,0⟩ ⟨day,0⟩)
    (closed c₁ ⟨day,0⟩ ⟨day,0⟩) (slices k vs)
  have flow := exchange d.case.schedule.units (closed c₀ ⟨day,0⟩ ⟨day,0⟩)
    (closed c₁ ⟨day,0⟩ ⟨day,0⟩)
  rw [same.2.1]
  omega

end Obligations.Audit.BatchCounterBalance
