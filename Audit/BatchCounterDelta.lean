import Audit.BatchCounterTotals
import Audit.JournalDelta

namespace Obligations.Audit.BatchCounterDelta
open BatchPayments BatchCounterBands ConfirmedCoverage CoverageMultiplicity JournalDelta
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (k : Debt P) (d : Discharge.Duty String P) (cut seen : Moment)

def observation (b : Discharge.Book String P) (c : Delay.Case String P) (n : Nat) :=
  b.findDuty k = .ok d ∧ b.history k cut seen = .ok c ∧ b.remaining k cut seen = .ok n

theorem size (b : Discharge.Book String P) (c : Delay.Case String P) (n : Nat)
    (clock : seen.before cut = false) (plain : Plain d.case cut)
    (ok : observation k d cut seen b c n) :
    n + net d.case.schedule.units (closed c cut seen) = d.case.schedule.units := by
  obtain ⟨f,h,r⟩ := ok
  have bal := BookCoverage.balance b k cut seen d c n clock plain f h r
  unfold BookCoverage.ended Delay.Case.whole at bal
  have same : c.schedule.units = d.case.schedule.units := by
    rw [(b.history_preserves_facts k d cut seen c f h).2]
  rw [same] at bal
  exact bal

variable (b₀ b₁ : Discharge.Book String P) (c₀ c₁ : Delay.Case String P)
  (n₀ n₁ : Nat) (vs : List (Posting P))

theorem reconcile (clock : seen.before cut = false) (plain : Plain d.case cut)
    (before : observation k d cut seen b₀ c₀ n₀) (after : observation k d cut seen b₁ c₁ n₁)
    (keep : ∀ p ∈ closed c₀ cut seen, p ∈ closed c₁ cut seen)
    (tags : names vs) (ok : check d.case.schedule.units (slices k vs) = true) :
    let face := d.case.schedule.units
    let old := closed c₀ cut seen
    let final := closed c₁ cut seen
    let entries := slices k vs
    n₁ + charge k vs + other face old final entries =
      n₀ + priorOverlap face old entries + absent face old final entries := by
  dsimp only
  have first := size k d cut seen b₀ c₀ n₀ clock plain before
  have last := size k d cut seen b₁ c₁ n₁ clock plain after
  have rise := BookGrowth.count d.case.schedule.units _ _ keep
  have change := difference d.case.schedule.units (closed c₀ cut seen) (closed c₁ cut seen)
    (slices k vs)
  rw [(BatchCounterBands.balance k vs _ tags ok).2.1]
  omega

theorem exactRemaining (clock : seen.before cut = false) (plain : Plain d.case cut)
    (before : observation k d cut seen b₀ c₀ n₀) (after : observation k d cut seen b₁ c₁ n₁)
    (keep : ∀ p ∈ closed c₀ cut seen, p ∈ closed c₁ cut seen)
    (tags : names vs) (ok : check d.case.schedule.units (slices k vs) = true)
    (matchUnits : ∀ u, u < d.case.schedule.units →
      hit (slices k vs) u = (hit (closed c₁ cut seen) u && !hit (closed c₀ cut seen) u)) :
    n₁ + charge k vs = n₀ := by
  have eq := reconcile k d cut seen b₀ b₁ c₀ c₁ n₀ n₁ vs clock plain before after keep tags ok
  dsimp only at eq
  have zeros :
      other d.case.schedule.units (closed c₀ cut seen) (closed c₁ cut seen) (slices k vs) = 0 ∧
      priorOverlap d.case.schedule.units (closed c₀ cut seen) (slices k vs) = 0 ∧
      JournalDelta.absent d.case.schedule.units (closed c₀ cut seen) (closed c₁ cut seen) (slices k vs) = 0 := by
    refine ⟨(tallyZero _ _).mpr ?_,(tallyZero _ _).mpr ?_,(tallyZero _ _).mpr ?_⟩
    all_goals
      intro u lt
      rw [matchUnits u lt]
      cases hit (closed c₀ cut seen) u <;> cases hit (closed c₁ cut seen) u <;> rfl
  rw [zeros.1,zeros.2.1,zeros.2.2] at eq
  simpa using eq

end Obligations.Audit.BatchCounterDelta
