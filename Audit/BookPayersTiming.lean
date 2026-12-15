import Audit.BookPayersOriginal
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


theorem ambiguous_now :
    read (wires false) "т" = .error .reimbursement ∧
    read (wires true) "т" = .error .reimbursement ∧
    read namedToday "т" = .ok (420,0) ∧
    attainable lines (wires false) "т" 390 0 ∧
    ¬ attainable lines (wires true) "т" 390 0 ∧
    attainable lines (wires true) "т" 420 0 := by
  refine ⟨rfl,rfl,rfl,competing.1,?_⟩
  rw [←test_iff _ _ _ (time true) _ (member true),←test_iff _ _ _ (time true) _ (member true)]
  decide

theorem named_alignment :
    read [BookTransferLog.first.2,BookTransferLog.second.2] "т" = .ok (420,0) := by rfl

end Obligations.Audit.BookPayers
