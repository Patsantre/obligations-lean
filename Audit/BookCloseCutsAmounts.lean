import Audit.BookCloseCutsFile
namespace Obligations.Audit.BookCloseCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Termination
open BookPauseCuts BookReviewCuts

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open GuarantorLiability

def reimburse (credit : Bool) (due n a k : Nat) :=
  BookRecourse.covered (if credit then .full else .none) k ⟨n,due,a,0⟩

theorem splitPayment (credit : Bool) (due n a k : Nat) :
    reimburse credit due n a k =
      min n (max a (due+k)) - (if credit then 0 else min n due) := by
  cases credit <;> simp only [reimburse,BookRecourse.formula,BookRecourse.base,
    BookRecourse.floor,BookRecourse.extra,Cover.Share.amount] <;> simp <;> omega

theorem retained (due n a k : Nat) :
    n - reimburse true due n a k = n - max a (due+k) ∧
    reimburse true due n a k = min n due + reimburse false due n a k := by
  rw [splitPayment,splitPayment]
  simp
  omega

theorem consentOnly (due n a : Nat) :
    reimburse true due n a 0 = min n (max due a) :=
  BookRecourse.consent ⟨n,due,a,0⟩

def remainder (n : Nat) := (netExposure 17 n n 20).onDemand

theorem balance (n : Nat) :
    remainder n ≤ 17 - n ∧ remainder n ≤ 20 - n ∧ remainder n + min n 17 = 17 := by
  obtain ⟨h,k⟩ := exposureBounds 17 n n 20
  refine ⟨h,k,?_⟩
  simp only [remainder,netExposure]
  omega

def bill (n : Nat) (x : BookCap.Line) (room : Nat) :=
  (applyLimit (BookCap.gross x) (some room) .absenceOfIntentProved).map (remainder n + ·)

theorem amount (n : Nat) (x : BookCap.Line) (room : Nat) :
    bill n x room = .ok (17 - n + min (BookCap.gross x) room) := by
  have h := (balance n).2.2
  have e : remainder n = 17 - n := by omega
  rw [bill,BookCap.limited,e]
  rfl

end Obligations.Audit.BookCloseCuts
