import Audit.CurrencyConsistency

namespace Obligations.Audit.BookCurrency
open CurrencyClause CurrencyPayment

def quoted (rounding : Rounding) (x y n : Nat) : Prop :=
  match rounding with
  | .exact => x = n*y
  | .agreedHalfUp => 2*(n*y) ≤ 2*x+y ∧ 2*x+y < 2*(n*y)+2*y

theorem quote_iff (a : Nominal) (r : Rate) (m : Rounding) (n : Nat) :
    a.quote r m = .ok n ↔ quoted m (a.numerator*r.paymentUnits) (r.debtUnits*a.denominator) n := by
  let x := a.numerator*r.paymentUnits
  let y := r.debtUnits*a.denominator
  have pos : 0 < y := Nat.mul_pos r.positiveDebt a.positive
  cases m with
  | exact =>
    change (if x % y = 0 then Except.ok (x/y) else Except.error Issue.paymentRoundingNeeded) =
      .ok n ↔ x = n*y
    constructor
    · split
      · rename_i h
        intro e
        rw [← Except.ok.inj e,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)]
      · intro e; contradiction
    · intro e
      rw [e,if_pos (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left y n)),Nat.mul_div_cancel _ pos]
  | agreedHalfUp =>
    change Except.ok (ε := Issue) ((2*x+y)/(2*y)) = .ok n ↔
      2*(n*y) ≤ 2*x+y ∧ 2*x+y < 2*(n*y)+2*y
    have low := Nat.le_div_iff_mul_le (x := n) (y := 2*x+y) (show 0 < 2*y by omega)
    have hi := Nat.div_lt_iff_lt_mul (x := 2*x+y) (y := n+1) (show 0 < 2*y by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm n 2 y] at hi
    rw [Nat.mul_left_comm n 2 y] at low
    rw [Except.ok.injEq,← low,← hi]
    omega

theorem scale (m : Rounding) (x y n k : Nat) (pos : 0 < k) :
    quoted m (k*x) (k*y) n ↔ quoted m x y n := by
  cases m with
  | exact =>
    simp only [quoted,Nat.mul_left_comm n k]
    exact ⟨Nat.mul_left_cancel pos,congrArg (k * ·)⟩
  | agreedHalfUp =>
    simp only [quoted,Nat.mul_left_comm n k,Nat.mul_left_comm 2 k,← Nat.mul_add]
    exact ⟨fun h => ⟨Nat.le_of_mul_le_mul_left h.1 pos,Nat.lt_of_mul_lt_mul_left h.2⟩,
      fun h => ⟨Nat.mul_le_mul_left k h.1,Nat.mul_lt_mul_of_pos_left h.2 pos⟩⟩

theorem subtract (m : Rounding) (x y n p : Nat) (pos : 0 < y) (smaller : p < n)
    (ok : quoted m x y n) : p*y ≤ x ∧ quoted m (x-p*y) y (n-p) := by
  have le := Nat.mul_le_mul_right y smaller
  rw [Nat.succ_mul] at le
  cases m <;> simp only [quoted,Nat.mul_sub_right_distrib] at ok ⊢ <;> omega

theorem reduce_quote (a b : Nat) (pos : 0 < b) (r : Rate) (m : Rounding) (n : Nat) :
    (Nominal.reduced a b pos).quote r m = .ok n ↔ quoted m (a*r.paymentUnits) (r.debtUnits*b) n := by
  let z := Nominal.reduced a b pos
  rw [quote_iff,← scale _ _ _ _ b pos,← scale m (a*r.paymentUnits) _ _ z.denominator z.positive]
  have eq : b*z.numerator = z.denominator*a := by
    rw [Nat.mul_comm,Nat.mul_comm z.denominator]
    exact Nominal.reducedValue a b pos
  rw [← Nat.mul_assoc,eq,Nat.mul_assoc,Nat.mul_left_comm b r.debtUnits,
    Nat.mul_comm b z.denominator,Nat.mul_left_comm r.debtUnits z.denominator]

end Obligations.Audit.BookCurrency
