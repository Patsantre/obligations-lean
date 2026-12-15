import Audit.BookBasisTests
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def interval (l h : Nat) :=
  if l ≤ h then (BookJointAmounts.down (h-l)).map (fun i => i+l) else []

theorem interval_exact (l h n : Nat) : n ∈ interval l h ↔ l ≤ n ∧ n ≤ h := by
  unfold interval
  split
  · simp only [List.mem_map,BookJointAmounts.down_exact]
    constructor
    · rintro ⟨i,b,rfl⟩
      omega
    exact fun b => ⟨n-l,by omega,by omega⟩
  · simp only [List.not_mem_nil]
    constructor
    · exact False.elim
    intro x
    omega

open CourtAwardRange PenaltyConsistency

def awardsFor : Awards → List (Option Nat)
  | .openMinimum => [none]
  | .interval l h => (interval l h).map some

theorem awardsFor_exact (s : Awards) (v : Option Nat) :
    v ∈ awardsFor s ↔ s.admits v := by
  cases s <;> cases v <;> simp [awardsFor,Awards.admits,interval_exact]

def penalty (a : Assessment CourtHistory Penalty.MinimumUnitReading) :=
  awardsFor (awards a.history.accrued.amount a.history.floor a.reading)

theorem penalty_exact (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (valid : court.admissible a) (v : Option Nat) :
    v ∈ penalty a ↔ Witness court a v :=
  (awardsFor_exact ..).trans (awards_exact a valid v)

open SuretyConsistency

def filing (h : FilingBounds) :=
  interval (min h.collectible h.lower) (min h.collectible (h.upper+h.concurrent))

theorem filing_exact (a : Assessment FilingBounds Unit) (v : Nat) :
    v ∈ filing a.history ↔ Witness filingModel a v := by
  rw [filing,interval_exact]
  refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
  intro _ _ g rule
  cases g with
  | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ h
  | atLeast k => exact Nat.le_trans rule h.1
  | atMost k => exact Nat.le_trans h.2 rule
  | unresolved => trivial

end Obligations.Audit.BookEnumerate
