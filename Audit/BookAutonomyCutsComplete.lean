import Audit.BookAutonomyCutsShared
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

def entry (k d : Nat) : BookAutonomy.Line price :=
  ⟨{active := {id := k, originalCreditor := 1,debtor := 0,currency := 7,
               aroseOn := 0,readyFrom := 0,face := 25,assignment := some ⟨2,0⟩},
    declaration := ⟨110,100,17,k,2,0,25,d,.received d⟩,
    passiveReadyFrom := 0},rfl,rfl⟩

local notation "At" => BookAutonomyCuts.shared part objected intact yes seq
local notation "A" => [entry 20 12]
local notation "B" => [entry 20 11]
local notation "C" => [entry 21 15]
local notation "D" => [entry 21 14]

theorem examples105 :
    At A B 8 20 17 ∧ At C D 8 20 17 ∧ ¬ At (A ++ C) (B ++ D) 8 20 17 ∧
    At A B 0 20 20 ∧ At A B 5 20 20 ∧ ¬ At A B 6 20 20 := by
  simp only [← BookAutonomyCuts.decision105]
  decide

theorem boundary105 (x v : Nat) :
    (At A B x 20 17 ↔ x = 8) ∧
    (At A B x 20 20 ↔ x ≤ 5) ∧
    (At A B 8 20 v → v = 17) ∧
    (∀ z, ¬ At (A ++ C) (B ++ D) z 20 v) ∧
    conditioned.claim (dataAt 0) (request price 20) 15 = .error .conditionEvidence ∧
    conditioned.claim (dataAt 25) (request price 20) 15 = .ok none := by
  have h := (BookAutonomyCuts.examples105 part objected intact yes seq).1
  refine ⟨recover105 part objected intact yes seq A B 8 20 17 h (by decide) (by decide) x,?_,
    fun k => BookAutonomyCuts.unique105 part objected intact yes seq A B 8 20 v k 17 h,
    ?_,switch.2.1,switch.2.2.2.2⟩
  · rw [inverse105]
    simp [show BookAutonomy.check A B = true by decide] <;> omega
  intro z k
  have a := (inverse105 part objected intact yes seq _ _ _ _ _).mp k
  exact (by decide : BookAutonomy.check (A ++ C) (B ++ D) ≠ true) a.1

end Obligations.Audit.BookAutonomyCuts
