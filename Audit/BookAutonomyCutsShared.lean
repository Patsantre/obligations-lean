import Audit.BookAutonomyCutsClaims
namespace Obligations.Audit.BookAutonomyCuts
open BookPromiseCuts BookAutonomy
open BookPromise IndependentGuarantee
open Surety
open Surety.Deadline Surety.Change
open BookDischarge (jan feb dates succession_cases)
open BookChoiceGroups BookPriorityClaim BookCreditorCuts BookDepositCuts
open BookAccessoryCuts BookForfeit Penalty
open Security BookSynallagma PerformanceTerm
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192
set_option quotPrecheck false


variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => BookPromiseCuts.shared part objected intact yes seq 15 (exampleFile 6) none Bill BookChoiceGroups.single [] [] BookDepositCuts.blank [] true (12,15) none none 10 BookCreditorCuts.due dates BookPriorityClaim.requests mainLog early 0 reversed [] BookTriggerCuts.base sale BookExchangeCuts.full 1 portfolio BookPenaltyCuts.sample (BookSuretyCuts.contract true true 2) 16 BookWarningCuts.receipts BookWarningCuts.verified BookDischargeCuts.regular 15


variable (allow deny : List (BookAutonomy.Line price)) (x n v : Nat)

def shared :=
  Sheet (indexed .bank) 7 unknown x .independent (25-x) (25-x) ∧
  (indexed .bank).review = .ok (.independent price) ∧
  (∀ source, transaction.caseFor price (dataAt x) source = .error .differentInstrument) ∧
  stable x n v ∧ ∃ a, BookAutonomy.explains allow deny a

local notation "CaseAt" => BookAutonomyCuts.shared part objected intact yes seq allow deny

theorem decision105 :
    (BookAutonomy.check allow deny && decide (v = min (25-x) n)) = true ↔ CaseAt x n v := by
  rw [Bool.and_eq_true,BookAutonomy.check_iff,decide_eq_true_eq,shared,stableExact]
  constructor
  · rintro ⟨a,h⟩
    have t := (BookPromiseCuts.trial105 part objected intact yes seq _ _ _ _ _).mpr
      (alternatives x).1
    exact ⟨t,reviewed,fun s => (directions x s).1,h,a⟩
  exact fun h => ⟨h.2.2.2.2,h.2.2.2.1⟩

theorem inverse105 :
    CaseAt x n v ↔ BookAutonomy.check allow deny = true ∧
    ((n = 0 ∧ v = 0) ∨ (v = 0 ∧ 25 ≤ x) ∨
     (0 < v ∧ v = n ∧ x + v ≤ 25) ∨ (0 < v ∧ v < n ∧ x + v = 25)) := by
  rw [← decision105,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  omega

theorem unique105 (h : CaseAt x n v) (w : Nat) (k : CaseAt x n w) : v = w :=
  ((stableExact ..).mp h.2.2.2.1).trans ((stableExact ..).mp k.2.2.2.1).symm

theorem recover105 (h : CaseAt x n v) (pos : 0 < v) (less : v < n)
    (y : Nat) : CaseAt y n v ↔ y = x := by
  have a := (inverse105 part objected intact yes seq allow deny x n v).mp h
  simp only [inverse105,a.1,true_and]
  have eq := a.2
  omega

end Obligations.Audit.BookAutonomyCuts
