import Audit.BookBasisCount
namespace Obligations.Audit.BookBasis
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)

open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable (part objected intact yes : Bool) (seq : Sequence)

def excludes (j v : Pair) := decide (v ≠ j)

theorem exclude_exact (m : Mode) (js : List Pair) :
    candidates m excludes js = [] ↔ ∀ v ∈ space m, v ∈ js := by
  constructor
  · intro empty v b
    apply Classical.byContradiction
    intro no
    have h : v ∈ candidates m excludes js := List.mem_filter.mpr
      ⟨b,List.all_eq_true.mpr (fun j u => decide_eq_true (fun e : v = j => no (e.symm ▸ u)))⟩
    rw [empty] at h
    cases h
  intro all
  cases e : candidates m excludes js with
  | nil => rfl
  | cons v tail =>
    have h : v ∈ candidates m excludes js := by rw [e]; exact .head _
    obtain ⟨b,yes⟩ := List.mem_filter.mp h
    have bad := List.all_eq_true.mp yes v (all v b)
    simp [excludes] at bad

theorem sharp105 (m : Mode) (journal : Pair → Lawsuits String String) :
    ¬ simultaneous part objected intact yes seq m excludes journal ∧
      ∀ js : List Pair, js.length < (space m).length →
        ∃ v, explains part objected intact yes seq m excludes journal js v := by
  refine ⟨(obstruction ..).mpr
    ⟨space m,Nat.le_refl _,(exclude_exact ..).mpr (fun _ b => b)⟩,?_⟩
  intro js lt
  cases e : candidates m excludes js with
  | nil => exact False.elim (Nat.not_le_of_lt lt
      (covering _ _ (distinct105 m) ((exclude_exact m js).mp e)))
  | cons v _ =>
    exact ⟨v,(candidates_exact ..).mp (by rw [e]; exact .head _)⟩

inductive Condition where | low | small | total deriving DecidableEq
def limits (a b c : Nat) (j : Condition) (v : Pair) :=
  match v with
  | (some x,some n) =>
    match j with
    | .low => decide (x ≤ a)
    | .small => decide (n ≤ (b : Int))
    | .total => decide ((c : Int) ≤ (x : Int) + n)
  | _ => false

def trial (m : Mode) (a b c : Nat) (js : List Condition) :=
  candidates m (limits a b c) js

def allThree := [Condition.low,.small,.total]

theorem triple :
    trial .awaiting 16 10 27 allThree = [] ∧
    trial .awaiting 16 10 26 allThree = [(some 16,some 10)] ∧
    trial .awaiting 16 10 27 [.low,.small] ≠ [] ∧
    trial .awaiting 16 10 27 [.low,.total] ≠ [] ∧
    trial .awaiting 16 10 27 [.small,.total] ≠ [] := by
  decide

end Obligations.Audit.BookBasis
