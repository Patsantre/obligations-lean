import Audit.CreditMoneyReplay

namespace Obligations.Audit.CreditMoneyConsensus
open CreditMoneyRegistry CreditMoneyReadings CreditMoneySeries CreditMoneyReplay
variable {I : Type}

def common (b : Balance I) (xs : List (Step I)) (i : I) : Option Nat :=
  let d := closing .designated b xs i
  let w := closing .whole b xs i
  if d = w then some d else none

theorem whole (b : Balance I) (xs : List (Step I)) (i : I) :
    closing .whole b xs i = b i - sum (fun x => x.cash i) xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [closing,ih,sum]
    exact Nat.sub_sub ..

theorem balance (b : Balance I) (xs : List (Step I)) (vs : List (Report I))
    (ok : valid .designated b xs) (w : realizes .designated b xs vs) (i : I) :
    closing .whole b xs i =
      closing .designated b xs i - sum (fun v => (v i).unused) vs := by
  rw [whole]
  obtain ⟨debt,cash⟩ := conserved _ _ _ _ ok w i
  rw [← debt,← cash,Nat.add_sub_add_left]

theorem gap (b : Balance I) (xs : List (Step I)) (vs : List (Report I))
    (ok : valid .designated b xs) (w : realizes .designated b xs vs) (i : I) :
    common b xs i = none ↔ 0 < closing .designated b xs i ∧
      0 < sum (fun v => (v i).unused) vs := by
  simp [common,balance b xs vs ok w i]
  exact (show ∀ a b : Nat, a ≠ a - b ↔ 0 < a ∧ 0 < b from by intros; omega) _ _

variable {P : Type} [DecidableEq P] {book : Discharge.Book String P}
  {keys : I → Discharge.Target String P}

theorem fromBook (t : Surety.Moment) (n : Balance I) (xs : List (Frame book keys))
    (ok : continuous t n xs) (i : I) :
    common n (xs.map step) i = none ↔ 0 < closing .designated n (xs.map step) i ∧
      0 < sum (fun v => (v i).unused) (xs.map report) := by
  obtain ⟨left,eq,_⟩ := replay t n xs ok
  exact gap _ _ _ left ((CreditMoneySeries.exact _ _ _ _ left).mpr eq.symm) i

end Obligations.Audit.CreditMoneyConsensus
