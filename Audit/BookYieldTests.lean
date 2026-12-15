import Audit.BookYieldTable
namespace Obligations.Audit.BookYield
open Consistency Composition InterestForUse UseInterestConsistency
open BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open PaymentComponents

theorem increased (d : Debt) (a : Agreement) (n : Nat) :
    (∃ m, (Capitalization.stipulated a n).base d = .ok m ∧ d.principal < m) ↔
      (a = .bankDeposit ∨ a = .businessOfBoth) ∧ 0 < n ∧ n ≤ d.useInterest := by
  cases a <;> by_cases h : n ≤ d.useInterest <;> simp [Capitalization.base,h] <;> omega

theorem invariant (d : Debt) (c : Capitalization) (costs delay : Nat) :
    c.base {d with costs := costs, delayInterest := delay} = c.base d := by
  cases c with
  | noClause => rfl
  | stipulated a _ => cases a <;> rfl

theorem alternatives :
    fits ⟨true,false,some 35000,none⟩ ∧
    fits ⟨true,false,none,some 35000⟩ ∧
    ¬ fits ⟨true,true,some 35000,none⟩ ∧
    ¬ fits ⟨false,false,some 35000,none⟩ ∧
    ¬ fits ⟨true,false,some 35000,some 0⟩ := by
  simp [limits,Option.orElse]

theorem unknown :
    accrued (assess ⟨true,false,none,none⟩).history 1 = .error .rateMissing ∧
    accrued (assess ⟨true,true,none,none⟩).history 1 = .ok 0 := ⟨rfl,rfl⟩

end Obligations.Audit.BookYield
