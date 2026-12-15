import Audit.BookTermRegisterJournal
namespace Obligations.Audit.BookTermRegister
open PerformanceTerm ReciprocalPerformance BookClock BookReceipt RecipientPayment
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable (x : Ledger) (v : Version) (w : Bool) (d : Nat)

def start := fullDay (dealOf v) (journal (flow x w)) .customer d
def advance : Schedule :=
  (start x v w d).elim .awaitingEvent fun t => .determined (v.allowance.window v.cal t)
def refuse := decide (v.cal.lastDay v.lastPay < d ∧ received x w d < v.advance)

theorem starts (t : Nat) :
    start x v w d = some t ↔ t ≤ d ∧ v.advance ≤ received x w t ∧
      ∀ i, i < t → received x w i < v.advance := by
  rw [start,first_exact]
  simp only [suppliedExact,show (dealOf v).total .customer = v.advance from Nat.one_mul _]
  have h (i) : min v.advance (received x w i) = v.advance ↔ v.advance ≤ received x w i := by omega
  simp [h]

theorem notYet :
    start x v w d = none ↔ received x w d < v.advance := by
  rw [start,pending,suppliedExact]
  rw [show (dealOf v).total .customer = v.advance from Nat.one_mul _]
  omega

theorem scheduleExact :
    due (dealOf v) (journal (flow x w)) .provider d v.cal v.allowance =
      .ok (advance x v w d) := by
  unfold advance
  cases e : start x v w d with
  | some n => exact advance_dates _ _ _ _ _ _ _ e
  | none =>
    apply (awaiting ..).mpr
    exact (pending ..).mp e

theorem refusalExact :
    protection (dealOf v) (deal .provider v.cal v.allowance v.lastPay)
      (journal (flow x w)) .provider .refuse none d =
      .ok ⟨if refuse x v w d then 1 else 0,.unnecessary⟩ := by
  rw [refusal_exact,stock]
  have h : supplied (dealOf v) (journal (flow x w)) Side.provider.other d ≠
      (dealOf v).total Side.provider.other ↔ received x w d < v.advance :=
    (pending ..).symm.trans (notYet ..)
  simp [h,refuse]

abbrev Branch := Schedule × Bool
def outcome : Branch := (advance x v w d,refuse x v w d)

def complies (y : Branch) :=
  due (dealOf v) (journal (flow x w)) .provider d v.cal v.allowance = .ok y.1 ∧
  protection (dealOf v) (deal .provider v.cal v.allowance v.lastPay)
    (journal (flow x w)) .provider .refuse none d =
    .ok ⟨if y.2 then 1 else 0,.unnecessary⟩

theorem compliesExact (y : Branch) : complies x v w d y ↔ y = outcome x v w d := by
  rw [complies,scheduleExact,refusalExact]
  rcases y with ⟨a,b⟩
  cases b <;> cases e : refuse x v w d <;> simp [outcome,e,eq_comm]

end Obligations.Audit.BookTermRegister
