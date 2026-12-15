import Audit.BookDiagnosisPositive
namespace Obligations.Audit.BookDiagnosis.Positive
open BookFill BookFill.ChargeTests BookSanctionTests BookChronology
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive Variant where
  | registered | waiting | minimum

def termsOf : Variant → BookSanctions.Terms String String
  | .registered => policy
  | .waiting => pending
  | .minimum => tiny

def offsetOK : Variant → Option Nat → Bool
  | .registered, x => x == some 16
  | .waiting, some v => decide (12 ≤ v ∧ v ≤ 39)
  | .minimum, none => true
  | _, _ => false

def bankOK : Option Int → Bool
  | none => true
  | some v => decide (0 ≤ v ∧ v ≤ 30)

variable (part objected intact yes : Bool) (seq : Sequence)
variable (m : Variant) (x : Option Nat) (gap : Option Int)
variable (ys : Lawsuits String String) (n : Nat)

def screen : Bool :=
  let d := summaryOf (receive cappedOut 5 partialSale) endDate 8 ys
  (offsetOK m x && bankOK gap) && decide (lo 500 d ≤ n ∧ n ≤ hi 500 d)

theorem accept : (offsetOK m x && bankOK gap) = true ↔
    BookGround.audit105 (termsOf m) part objected intact yes seq x gap := by
  have h := BookGround.cases105 part objected intact yes seq x gap
  have b : bankOK gap = true ↔ admittedDifference gap := by
    cases gap <;> simp [bankOK, admittedDifference]
  rw [Bool.and_eq_true,b]
  cases m with
  | registered => rw [termsOf,h.1]; simp [offsetOK]
  | waiting => rw [termsOf,h.2.1]; cases x <;> simp [offsetOK]
  | minimum => rw [termsOf,h.2.2]; cases x <;> simp [offsetOK]

theorem executable : screen m x gap ys n = true ↔
    can (termsOf m) part objected intact yes seq x gap ys n := by
  rw [range _ _ _ _ _ _ _ _ [] ys n, reduced]
  unfold screen
  simp only [Bool.and_eq_true (offsetOK m x && bankOK gap),decide_eq_true_eq,
    accept part objected intact yes seq m x gap]


variable (qs : List (Lawsuits String String × Nat))

def batch := (offsetOK m x && bankOK gap) && compatible qs

theorem batch_iff : batch m x gap qs = true ↔
    together (termsOf m) part objected intact yes seq x gap qs := by
  rw [together_iff, batch, Bool.and_eq_true, accept part objected intact yes seq m x gap]

end Obligations.Audit.BookDiagnosis.Positive
