import Audit.BookBasisSharp
namespace Obligations.Audit.BookBasis
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)

open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable (part objected intact yes : Bool) (seq : Sequence)

theorem bounds105 (a b c : Nat) :
    trial .awaiting a b c allThree ≠ [] ↔
      12 ≤ a ∧ c ≤ min a 39 + min b 30 := by
  have hit (x : Nat) (n : Int) :
      (some x,some n) ∈ trial .awaiting a b c allThree ↔
        (12 ≤ x ∧ x ≤ 39) ∧ (0 ≤ n ∧ n ≤ 30) ∧ x ≤ a ∧ n ≤ (b : Int) ∧ (c : Int) ≤ x + n := by
    unfold trial candidates
    rw [List.mem_filter,space_exact true false true true .deathFirst,contract,pending_range105]
    simp [allThree,limits,admittedDifference,and_assoc]
  constructor
  · intro yes
    cases e : trial .awaiting a b c allThree with
    | nil => contradiction
    | cons v _ =>
      have m : v ∈ trial .awaiting a b c allThree := by rw [e]; exact .head _
      have h := (List.mem_filter.mp m).2
      rcases v with ⟨_|x,_|n⟩ <;> try (simp [allThree,limits] at h; done)
      have z := (hit x n).mp m
      omega
  rintro ⟨lo,hi⟩ bad
  have m := (hit (min a 39) (min b 30 : Nat)).mpr (by omega)
  rw [bad] at m
  cases m

theorem coupled105 (journal : Condition → Lawsuits String String) (a b c : Nat) :
    simultaneous part objected intact yes seq .awaiting (limits a b c) journal ↔
      12 ≤ a ∧ c ≤ min a 39 + min b 30 := by
  have all : ∀ j, j ∈ allThree := by intro j; cases j <;> decide
  exact (singleList _ _ _ _ _ _ _ _ allThree all).trans (bounds105 a b c)

def sample (mask : Nat) : List (ParagraphFields.Report Nat (fun _ => Nat)) :=
  ((BookJointAmounts.down 3).filter fun i => mask.testBit i).map fun i k =>
    if k = 0 then some (i / 2) else if k = 1 then some (i % 2) else none

def simulate (a b c : Nat) (ks : List Nat) :=
  (search ks [sample a,sample b,sample c]).length

theorem missed :
    simulate 1 2 3 [0] > 0 ∧ simulate 1 2 3 [0,1] = 0 ∧
    simulate 3 6 5 [0,1] = 0 ∧ simulate 3 6 7 [0,1] = 1 := by decide

end Obligations.Audit.BookBasis
