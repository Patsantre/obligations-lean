import Audit.BookSubrogCutsShared
namespace Obligations.Audit.BookSubrogCuts
open Surety
open BookSubrogation (junior priority_example heir_example mixed interest_in_base)
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def statement : Report Nat := ⟨4,10,12,2,3,⟨3,10,0⟩,9⟩

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16

theorem examples105 :
    Sheet [] statement 0 16 ∧ Sheet [] statement 10 10 ∧
    ¬ Sheet [] {statement with offeredCash := 0} 0 16 ∧
    ¬ Sheet [] {statement with budget := 11} 0 16 ∧
    ¬ Sheet [⟨14,1⟩] statement 0 16 := by
  simp only [← decision105]
  decide

def succession : Report String := ⟨0,0,0,0,0,⟨"наследник",40,0⟩,40⟩

theorem successionExact (p : Nat) :
    explains succession 50 0 50 p ↔ 40 ≤ p ∧ p ≤ 50 := by
  rw [exactPayment]
  change true = true ∧ 40 ≤ p ∧ p ≤ 50 ↔ _
  simp

theorem risk :
    explains succession 50 0 50 50 ∧
    50 - succession.heir.available 50 = 10 :=
  ⟨(successionExact _).mpr (by decide),heir_example.2⟩

theorem orders :
    junior (balances 21 2 10) 12 0 = junior ⟨5,5⟩ 6 0 ∧
    junior (balances 21 2 10) 12 2 = junior ⟨5,5⟩ 6 2 ∧
    (Balances.mk 5 5).distribute 6 = .ok ⟨5,1,0,⟨0,4⟩⟩ ∧
    (Balances.mk 5 5).distribute 6 (.agreed 3) = .ok ⟨3,3,0,⟨2,2⟩⟩ :=
  ⟨rfl,priority_example.2.2.symm,priority_example.1,priority_example.2.1⟩

theorem mixedTransfer :
    transfer mixed 2 3650 3650 ∧
    mixed.additional 3 (.interestOnPayment 2 (fun _ => (.common,some 1000)) .exact 0) = .ok 1 := by
  have e := transferExact mixed 2 rfl rfl
  rw [interest_in_base.1] at e
  exact ⟨e,interest_in_base.2.1⟩

theorem boundary105 :
    Sheet [] statement 10 10 ∧ ¬ Sheet [] {statement with offeredCash := 0} 0 16 ∧
    (∀ p, explains statement 21 2 16 p ↔ p = 10) ∧
    junior (balances 21 2 10) 12 2 = junior ⟨5,5⟩ 6 2 ∧
    (explains succession 50 0 50 50 ∧ 50 - succession.heir.available 50 = 10) ∧
    transfer mixed 2 3650 3650 := by
  obtain ⟨_,h,no,_,_⟩ := examples105 part objected intact yes seq
  obtain ⟨k,p,_,_,l,u,_,_,e⟩ := interval105 part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 [] statement 10 10 h
  refine ⟨h,no,?_,orders.2.1,risk,mixedTransfer.1⟩
  change 2 ≤ k at l
  change k ≤ 3 at u
  have a : k = 2 ∨ k = 3 := by omega
  rcases a with rfl|rfl <;> intro z <;>
    refine (e z).trans ?_ <;> change 10 ≤ z ∧ z ≤ 10 ↔ z = 10 <;> omega

end Obligations.Audit.BookSubrogCuts
