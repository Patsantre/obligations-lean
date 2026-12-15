import Audit.BookTermRegisterDates
namespace Obligations.Audit.BookTermRegister
open PerformanceTerm ReciprocalPerformance BookClock BookReceipt RecipientPayment
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable (x : Ledger) (v : Version)
open BookReceiveRegister (disputed fits)
def split (x : Ledger) (v : Version) :=
  disputed x.1.2 ∧ seen 2 x.1.2.route.receipts < v.advance ∧ v.advance ≤ 1500

theorem sameStart (d : Nat) :
    advance x v false d = advance x v true d ↔
      start x v false d = start x v true d := by
  unfold advance
  cases start x v false d <;> cases start x v true d <;>
    simp [Option.elim]
  rename_i a b
  constructor
  · intro h
    have k := congrArg Window.first h
    cases z : v.allowance <;> simpa [z,Allowance.window,Window.extendEnd] using k
  rintro rfl
  rfl

theorem crossing (ok : fits x.1.2 = true) (d : Nat) :
    advance x v false d ≠ advance x v true d ↔ 2 ≤ d ∧ split x v := by
  have lo (k : Nat) : received x false k = seen k x.1.2.route.receipts :=
    (BookReceiveRegister.amounts _ ok k).1
  have hi (k : Nat) : received x true k =
      (if x.1.2.route.authority = .formerPower false .neitherKnewNorShouldHaveKnown
       then if 2 ≤ k then 1500 else 0 else seen k x.1.2.route.receipts) :=
    (BookReceiveRegister.amounts _ ok k).2
  have early (k : Nat) (lt : k < 2) : seen k x.1.2.route.receipts = 0 :=
    unseen _ _ (by rw [((BookReceiveRegister.fitsExact _).mp ok).1]; exact lt)
  have bound (k : Nat) : seen k x.1.2.route.receipts ≤ 1500 := by
    have b := Nat.le_trans (seen_bounds _ (Nat.le_refl k)).2 x.1.2.route.capped
    rw [((BookReceiveRegister.fitsExact _).mp ok).1] at b
    exact b
  have pos := v.positive
  rw [Ne,sameStart]
  unfold split BookReceiveRegister.disputed
  by_cases h : x.1.2.route.authority = .formerPower false .neitherKnewNorShouldHaveKnown
  · have wide (i) := hi i
    simp only [h,if_true] at wide
    by_cases a : 2 ≤ d
    · by_cases b : v.advance ≤ 1500
      · have t : start x v true d = some 2 := by
          rw [starts]
          refine ⟨a,by simpa [wide] using b,?_⟩
          intro i l
          simpa [wide,Nat.not_le_of_lt l] using pos
        have prev (i : Nat) (l : i < 2) : received x false i < v.advance := by
          rw [lo,early i l]
          exact pos
        rw [t,starts]
        rw [and_iff_right a,and_iff_left prev,lo]
        simp [a,h,b]
      have left : start x v false d = none := (notYet ..).mpr (by rw [lo];have := bound d; omega)
      have right : start x v true d = none := (notYet ..).mpr (by rw [wide,if_pos a];omega)
      simp [left,right,b]
    have left : start x v false d = none := (notYet ..).mpr (by rw [lo,early d (by omega)]; exact pos)
    have right : start x v true d = none := (notYet ..).mpr (by rw [wide,if_neg a];exact pos)
    simp [a,left,right]
  have eq : start x v false d = start x v true d := by
    apply journal_agreement
    intro k _
    simp only [suppliedExact,lo,hi,h,if_false]
  simp [h,eq]

end Obligations.Audit.BookTermRegister
