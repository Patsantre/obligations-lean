import Audit.BookCloseCutsShared
namespace Obligations.Audit.BookCloseCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Termination
open BookPauseCuts BookReviewCuts

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (loss room total : Nat) (x : BookCap.Line)

local notation "At" => BookCloseCuts.shared part objected intact yes seq

theorem examples105 :
    At 6 3 20 ⟨2,4,1⟩ ∧ At 11 5 22 ⟨2,4,1⟩ ∧ At 6 9 22 ⟨2,4,1⟩ ∧
    ¬ At 12 3 20 ⟨2,4,1⟩ ∧ ¬ At 6 3 17 ⟨2,4,1⟩ ∧ ¬ At 6 9 24 ⟨2,4,1⟩ := by
  simp only [← decision105]
  decide

theorem inverse105 :
    At loss room total x ↔
      6 ≤ loss ∧ loss ≤ 11 ∧ 17 ≤ total ∧ total ≤ 17 + BookCap.gross x ∧
      (if total < 17 + BookCap.gross x then room = total - 17 else total - 17 ≤ room) := by
  rw [← decision105,accept,decide_eq_true_eq]
  split <;> omega

open GuarantorLiability

theorem boundary105 (n a k : Nat) :
    (At loss room total x ↔ accept loss room total x = true) ∧
    (∀ u, At loss room total x → At loss room u x → total = u) ∧
    (applyLimit (BookCap.gross x) (some room) .unresolved = .error .limit ↔ room < BookCap.gross x) ∧
    n - reimburse true 17 n a k = n - max a (17+k) ∧
    reimburse true 17 n a k = min n 17 + reimburse false 17 n a k ∧
    recoveryOf (paid 18) 18 = .error .orderOfPayment ∧
    checkedRecovery (ordered 18) 17 = .ok 17 ∧
    checkedRecovery (ordered 18) 18 = .ok 18 ∧
    recoveryOf BookCloseCuts.disputed 0 = .ok (17,0,0) ∧
    checkedRecovery BookCloseCuts.disputed 0 = .error (.caseData .paymentRecord) ∧
    closedAt excluded now = .ok (.closed,[ended],some claim) ∧
    checkedBalance excluded 17 now = .ok none := by
  exact ⟨(decision105 ..).symm,unique105 part objected intact yes seq loss room total x,
    BookCap.gap x room,(retained ..).1,(retained ..).2,payments.2.2.2.2.2,
    screenedPayments.2.1,screenedPayments.2.2.1,mismatch.2.2.2,screenedPayments.2.2.2,
    mismatch.1,mismatch.2.1⟩

end Obligations.Audit.BookCloseCuts
