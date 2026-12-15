import Audit.BookCloseCutsNotice
import Audit.BookCloseCutsAmounts
namespace Obligations.Audit.BookCloseCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Termination
open BookPauseCuts BookReviewCuts

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (loss room total : Nat) (x : BookCap.Line)


def history :=
  closedAt normal now = .ok (.closed,[ended],some claim) ∧
  closedAt (paid 17) later = .ok (.closed,[ended],none) ∧
  (∃ r, inspect (paid 17) later = .ok r ∧ r.events.length = 2 ∧ candidates r) ∧
  snapshot = BookRelease.state false [] 21 ∧
  (servedAt 1).map timing =
    (BookRelease.response [BookRelease.knowledge] [BookRelease.message "наследник" true]).map timing ∧
  recoveryOf (paid 17) 0 = .ok (17,0,0) ∧
  checkedRecovery (paid 17) 0 = .ok (reimburse true 17 17 0 0)

theorem established : history := by
  have h : reimburse true 17 17 0 0 = 17 := consentOnly 17 17 0
  unfold history
  rw [h]
  exact ⟨closing.1,closing.2.2.1,firstAfterPayment,document.1,comparison.1,payments.1,screenedPayments.1⟩

def shared :=
  BookPauseCuts.shared part objected intact yes seq 17 records loss ∧ history ∧
  (bill 17 x room).map (17 + ·) = .ok total

def accept := decide (6 ≤ loss ∧ loss ≤ 11 ∧ 17 + min (BookCap.gross x) room = total)

local notation "At" => BookCloseCuts.shared part objected intact yes seq

theorem decision105 : accept loss room total x = true ↔ At loss room total x := by
  rw [shared,BookPauseCuts.losses105,and_iff_right established,amount,accept,decide_eq_true_eq]
  simp [Except.map,and_assoc]

theorem unique105 (u : Nat) (h : At loss room total x) (v : At loss room u x) :
    total = u := by
  exact Except.ok.inj (h.2.2.symm.trans v.2.2)

end Obligations.Audit.BookCloseCuts
