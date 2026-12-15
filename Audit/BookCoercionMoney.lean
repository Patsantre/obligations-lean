import Audit.BookCoercionWork
namespace Obligations.Audit.BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (mode : Reading) (y : Block.values (workBlock String))

def checkedWork :=
  y .court = (if mode = .author then 0 else 9 : Nat) ∧
  (∀ p, (y .retained).2 ("К","Д",p) ↔
    p = Content.perform (BookElection.Act.work "ремонт") ∧ mode = .hypotheticalOrder) ∧
  (y .expense).additionalCost = 11 ∧
  (y .extra).1.primary = 5 ∧ (y .extra).1.againstAdditional = 4 ∧
  (y .priority).claims.total = 13 ∧ BookRemedies.separate y

theorem basis :
    (BookElection.hearing (job mode).file (job mode).hearing).BasisForCoercion ↔
      mode = .hypotheticalOrder := by
  cases mode
  · exact iff_of_false (fun h => h.2 ⟨.natureOfDuty,.inr rfl⟩) (by decide)
  exact iff_of_true original_assumption.1.1 rfl

theorem amounts_exact (sol : Block.solved T sarbash (workBlock String) (workSource (job mode)) y) :
    checkedWork mode y := by
  have wc := work_read (job mode) T sarbash y (valid mode) sol
  obtain ⟨_,_,_,court,retained,_,_,_,cost,sum,extra,total⟩ := wc
  have amount : BookWork.lossBy (job mode).file (job mode).quote (job mode).spot (job mode).method = 11 := by
    cases mode <;> rfl
  have paid : (job mode).flow.paid = 6 := by cases mode <;> rfl
  rw [paid] at sum total
  have senior : (job mode).flow.seniorDebt = 8 := by cases mode <;> rfl
  rw [senior,amount] at total
  rw [amount] at sum
  have left : (y .extra).1.primary = 5 := by omega
  rw [left] at extra
  refine ⟨?_,?_,?_,left,?_,by omega,BookRemedies.distinct _ _ (work_read _ T sarbash y (valid mode) sol)⟩
  · rw [court]; cases mode <;> rfl
  · intro p
    have e := retained p
    rw [basis] at e
    cases mode <;> exact e
  · rw [cost]; cases mode <;> rfl
  rw [extra]; cases mode <;> rfl

end Obligations.Audit.BookCoercion
