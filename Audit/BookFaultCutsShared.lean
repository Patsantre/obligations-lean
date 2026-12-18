import Audit.BookFaultCutsContract
import Audit.BookFaultCutsDelay
namespace Obligations.Audit.BookFaultCuts
open Damages BookMixedRisk
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (a b c rule : Option Bool) (retained left : Nat)

def comparison (keep due : Nat) :=
  keep < 2600 ∧
  assessAt false false keep 2100 = .ok (2600-keep,due) ∧
  assessAt true true keep 2100 = .ok (2600-keep,due) ∧
  assessAt false true keep 2100 = .ok (0,0)

theorem matchesAmount :
    comparison retained left ↔ retained < 2600 ∧ retained-2100 = left := by
  by_cases h : retained < 2600
  · obtain ⟨u,v,w⟩ := reduction retained 2100 h
    simp [comparison,u,v,w,h]
  · simp [comparison,h]

def shared (i j k h : Bool) (s : Sequence) (x y z law : Option Bool) (keep due : Nat) :=
  BookBalanceCuts.shared i j k h s 100 100 200 150 due ∧
  (staff x y z = 10 ∧ contractor law = 10) ∧
  (careful BookMixedRisk.yes BookMixedRisk.yes).decide (t 7) (t 7) = .businessRisk ∧
  comparison keep due ∧
  BookBarrier.active 8 10 9 = some true ∧
  blocked.covers actor scope (.delay (BookOverdue.day 9)) (BookOverdue.day 20) = .ok (some false) ∧
  blocked.covers actor scope (.delay (BookOverdue.day 10)) (BookOverdue.day 20) = .ok (some true)

def accept (x y z law : Option Bool) (keep due : Nat) :=
  decide ((x = some true ∧ y = some true ∧ z = some true ∧ law = some false) ∧
    2300 ≤ keep ∧ keep ≤ 2450 ∧ keep = due + 2100)

theorem rangeOf :
    BookBalanceCuts.shared part objected intact yes seq 100 100 200 150 left ↔
      200 ≤ left ∧ left ≤ 350 := by
  rw [← BookBalanceCuts.decision105,BookBalanceCuts.accept,decide_eq_true_eq]
  exact and_iff_right (by decide : 100 ≤ 100)

theorem decision105 :
    accept a b c rule retained left = true ↔
    BookFaultCuts.shared part objected intact yes seq a b c rule retained left := by
  rw [accept,decide_eq_true_eq,BookFaultCuts.shared,rangeOf,route,
    and_iff_right (business BookMixedRisk.yes BookMixedRisk.yes rfl rfl),matchesAmount,
    and_iff_right ((barrier 9).mpr (by decide)),and_iff_right without.1,and_iff_left resumption]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨by omega,u,by omega⟩
  · rintro ⟨v,u,w⟩
    exact ⟨u,by omega⟩

end Obligations.Audit.BookFaultCuts
