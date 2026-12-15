import Audit.BookQueuePeriodsCross
namespace Obligations.Audit.BookQueuePeriods
open BookChoiceGroups PaymentAllocation MaintenancePayments
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option quotPrecheck false




open BookLivingRegister PaymentComponents
def basic : Version := (one,fun _ => none)
def initial : Version := (late,fun s => if s = .first then some BookQueue.firstPrincipal else none)
def other : Version := (one,fun _ => some BookQueue.firstPrincipal)
def hidden (k : Nat) : Version :=
  let a := {award with second := {award.second with collectionCosts := k}}
  ((one.1,⟨a,[],.atPayment .first⟩),fun _ => none)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none








theorem examples105 :
    (Sheet) basic [initial] ∧ (Sheet) other [] ∧ ¬ (Sheet) basic [other] ∧
    BookLivingRegister.shared part objected intact yes seq 15 (exampleFile 6)
      none Bill single [] [] (hidden 1).1 [(hidden 5).1] true (12,15) none ∧
    ¬ (Sheet) (hidden 1) [hidden 5] ∧
    atDay (chart basic) .carry .second (some 3) 3 = some (.known (some (1,⟨0,0,12,0⟩))) ∧
    atDay (chart other) .carry .second (some 3) 3 = some (.known (some (1,⟨1,0,11,0⟩))) ∧
    atDay (chart basic) .carry .second (some 2) 2 = some (.known none) := by
  simp only [← decision105,← BookLivingRegister.decision105]
  decide

theorem boundary105 :
    (Sheet) other [] ∧
    (∃ b : Debt, atDay (chart other) .carry .second (some 3) 3 = some (.known (some (1,b))) ∧
      b.total+4 = 1+15 ∧ ∃ t, (cut (result other.1) .carry (some 3) 3).map
        (fun z => dueAt z .second) = some (.known t) ∧ b.principal ≤ t ∧
      (b.principal ≠ t ↔ PerformanceCostConsistency.earlier (debt 1 15)
        (policy other .second) .principal = 0 ∧ 0 < 1 ∧ 0 < 15 ∧ 0 < 4 ∧ 4 < 1+15)) ∧
    (atDay (chart other) .carry .second (some 2) 2 = some (.known none) ∧
      BookImpute.choose (BookImpute.binary 1 3 true false) = .ok (.firstThen .second) ∧
      (PairTiming.dated 1 3).defaultOrder .securedOtherwise .unsecured 2 = .firstThen .first ∧
      BookImpute.choose (BookImpute.binary 1 3 false true) = .ok (.firstThen .first)) := by
  have ok := (examples105 part objected intact yes seq).2.1
  refine ⟨ok,?_,?_⟩
  · exact residual105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      other [] true (12,15) none ok other (by simp) .carry .second (some 3)
      (by decide) 3 ⟨⟨16,4⟩,0⟩ 15 rfl (by decide) rfl
  exact security105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    other [] true (12,15) none ok other (by simp) .carry (some 2) (by decide) 2 (by decide) (by decide)

end Obligations.Audit.BookQueuePeriods
