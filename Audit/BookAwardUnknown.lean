import Audit.BookAwardRangeProof
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash
local notation "A" => awardDue e cash k
local notation "J" => junior e cash

def stageLaw (j k : Nat) : Stage → Prop
  | .unchanged => k + max 400 j = 550
  | .revise => k + max 400 j ≠ 550 ∧ j + k < 900
  | .paid => 900 ≤ j + k ∧ j < 1000
  | .absent => j = 1000

def mayLaw (j : Nat) : Stage → Prop
  | .unchanged => j ≤ 550
  | .revise => j < 900
  | .paid => 750 ≤ j ∧ j < 1000
  | .absent => j = 1000

def mustLaw (j : Nat) : Stage → Prop
  | .unchanged => False
  | .revise => 550 < j ∧ j < 750
  | .paid => 900 ≤ j ∧ j < 1000
  | .absent => j = 1000

theorem atAward (ok : k ≤ 150) (s : Stage) :
    awardStage e cash k = s ↔ stageLaw J k s := by
  have cap := (amounts e cash).1
  cases s <;> simp only [stageLaw,awardStage] <;>
    split <;> first | (simp; omega) | (split <;> first | (simp; omega) | (split <;> simp <;> omega))

theorem feasible (j : Nat) (s : Stage) :
    (∃ k, k ≤ 150 ∧ stageLaw j k s) ↔ mayLaw j s := by
  cases s <;> simp only [stageLaw,mayLaw] <;> constructor
  all_goals try (rintro ⟨k,h,v⟩; omega)
  · intro h; exact ⟨550 - max 400 j,by omega,by omega⟩
  · intro h
    by_cases eq : j = 550
    · exact ⟨1,by decide,by omega⟩
    exact ⟨0,by decide,by omega⟩
  · intro h; exact ⟨150,by decide,by omega⟩
  intro h; exact ⟨0,by decide,h⟩

theorem inevitable (j : Nat) (s : Stage) :
    (∀ k, k ≤ 150 → stageLaw j k s) ↔ mustLaw j s := by
  cases s <;> simp only [stageLaw,mustLaw] <;> constructor
  case unchanged.mpr => exact False.elim
  all_goals try (intro h k ok; omega)
  all_goals
    intro h
    have low := h 0 (by decide)
    have high := h 150 (by decide)
    have middle := h (550 - max 400 j) (by omega)
    omega

local notation "Out" => outcomeFor part objected intact yes seq e cash

theorem awardLaw (all : span allCredits 1 601) (ok : k ≤ 150) (s : Stage) :
    Out k s ↔ priced e ∧ stageLaw J k s := by
  rw [← stageExact _ _ _ _ _ _ _ _ all ok,← atAward e cash k ok s,← check_iff]
  unfold decideAward
  cases checkPrice e <;> simp

theorem mayStage (all : span allCredits 1 601) (s : Stage) :
    (∃ k, k ≤ 150 ∧ Out k s) ↔ priced e ∧ mayLaw J s := by
  rw [← feasible]
  constructor
  · rintro ⟨n,h,out⟩
    obtain ⟨price,law⟩ := (awardLaw _ _ _ _ _ _ _ _ all h s).mp out
    exact ⟨price,n,h,law⟩
  rintro ⟨price,n,h,law⟩
  exact ⟨n,h,(awardLaw _ _ _ _ _ _ _ _ all h s).mpr ⟨price,law⟩⟩

theorem mustStage (all : span allCredits 1 601) (s : Stage) :
    (∀ k, k ≤ 150 → Out k s) ↔ priced e ∧ mustLaw J s := by
  rw [← inevitable]
  constructor
  · intro out
    have h (n : Nat) (ok : n ≤ 150) := (awardLaw _ _ _ _ _ _ _ _ all ok s).mp (out n ok)
    exact ⟨(h 0 (by decide)).1,fun n ok => (h n ok).2⟩
  rintro ⟨price,law⟩ n h
  exact (awardLaw _ _ _ _ _ _ _ _ all h s).mpr ⟨price,law n h⟩

theorem fullCredit :
    decideAward e cash 150 = verdict105 e cash := by
  have cap := (amounts e cash).1
  have eq : awardStage e cash 150 = stage e cash := by
    cases h : stage e cash with
    | unchanged => exact (atAward e cash 150 (by decide) _).mpr (by
        have := (classification e cash).1.mp h; simp only [stageLaw]; omega)
    | revise => exact (atAward e cash 150 (by decide) _).mpr (by
        have := (classification e cash).2.1.mp h; simp only [stageLaw]; omega)
    | paid => exact (atAward e cash 150 (by decide) _).mpr (by
        have := (classification e cash).2.2.1.mp h; simp only [stageLaw]; omega)
    | absent => exact (atAward e cash 150 (by decide) _).mpr ((classification e cash).2.2.2.mp h)
  simp only [decideAward,verdict105,eq]

end Obligations.Audit.BookEarlySale
