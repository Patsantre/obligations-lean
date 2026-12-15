import Audit.BookRanksHistory
namespace Obligations.Audit.BookRanks
open Consistency Composition

open BookFill BookFill.ChargeTests BookReadings BookCoercion
open Intercreditor IntercreditorConsistency
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable (mode : Reading) (y : Block.values (workBlock String))
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

def ledger := BookWork.allocation (job mode).file (job mode).hearing (job mode).flow

theorem priority (ok : Block.solved T sarbash (workBlock String) (workSource (job mode)) y) :
    Witness allocation (ledger mode) (y .priority) := ok .priority

theorem three_units (ok : Block.solved T sarbash (workBlock String) (workSource (job mode)) y) :
    (y .priority).claims.senior = 5 ∧ (y .priority).claims.junior = 8 ∧
    (y .priority).stillToForward = 2 ∧
    ∀ xs : List Row, (∃ r q, recorded (ledger mode) (y .priority) r ∧
        matchesRows 8 (r::xs) q) ↔ total Row.promised xs ≤ 3 := by
  have w := priority mode y ok
  have eq : (ledger mode).history.opening.senior = 8 := by cases mode <;> rfl
  have s : (y .priority).claims.senior = 5 := by
    cases mode <;> exact w.2 () .senior 5 rfl
  have j : (y .priority).claims.junior = 8 := by
    cases mode <;> exact w.2 () .junior 8 rfl
  have f : (y .priority).stillToForward = 2 := by
    cases mode <;> exact w.2 () .forward 2 rfl
  refine ⟨s,j,f,fun xs => ?_⟩
  have h := extra_bank _ _ w xs
  rw [eq,f,s] at h
  exact h.trans (by omega)

end Obligations.Audit.BookRanks
