import Audit.BookCurrencyMath

namespace Obligations.Audit.BookCurrency
open CurrencyClause CurrencyPayment

theorem credit (b : Balance) (c : Conversion) (n p : Nat)
    (q : b.outstanding.quote c.rate c.rounding = .ok n) :
    ∃ z, b.credit c ⟨c.medium,p⟩ = .ok z ∧
      z.outstanding.quote c.rate c.rounding = .ok (n-p) ∧ z.excess = b.excess + (p-n) := by
  by_cases le : n ≤ p
  · refine ⟨_,fullPayment b c n p q le,?_,rfl⟩
    rw [quote_iff,Nat.sub_eq_zero_of_le le]
    have pos := c.rate.positiveDebt
    change quoted c.rounding (0*c.rate.paymentUnits) (c.rate.debtUnits*1) 0
    cases c.rounding <;> simp [quoted,Nominal.whole] <;> omega
  · let r := c.rate
    let a := b.outstanding
    have low := Nat.lt_of_not_ge le
    have bounds := subtract _ _ _ _ p (Nat.mul_pos r.positiveDebt a.positive) low
      ((quote_iff ..).mp q)
    rw [← Nat.mul_assoc p] at bounds
    refine ⟨_,partialPayment b c n p q low bounds.1,?_,?_⟩
    · change (Nominal.reduced (a.numerator*r.paymentUnits-p*r.debtUnits*a.denominator)
        (a.denominator*r.paymentUnits) (Nat.mul_pos a.positive r.positivePayment)).quote r c.rounding = _
      rw [reduce_quote,Nat.mul_comm _ r.paymentUnits,Nat.mul_comm a.denominator r.paymentUnits,
        Nat.mul_left_comm r.debtUnits r.paymentUnits,scale _ _ _ _ _ r.positivePayment]
      exact bounds.2
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt low)]

def applyRows (c : Conversion) : Balance → List Nat → Except Issue Balance
  | b,[] => .ok b
  | b,p::ps => (b.credit c ⟨c.medium,p⟩).bind fun z => applyRows c z ps

theorem credits (b : Balance) (c : Conversion) (n : Nat) (ps : List Nat)
    (q : b.outstanding.quote c.rate c.rounding = .ok n) :
    ∃ z, applyRows c b ps = .ok z ∧
      z.outstanding.quote c.rate c.rounding = .ok (n-ps.foldr (· + ·) 0) ∧
      z.excess = b.excess + (ps.foldr (· + ·) 0-n) := by
  induction ps generalizing b n with
  | nil => exact ⟨b,rfl,q,by simp⟩
  | cons p ps ih =>
    obtain ⟨mid,e,val,cash⟩ := credit b c n p q
    obtain ⟨z,run,due,extra⟩ := ih mid _ val
    refine ⟨z,?_,?_,?_⟩
    · rw [applyRows,e]
      exact run
    · rw [List.foldr_cons,← Nat.sub_sub]
      exact due
    · rw [List.foldr_cons]
      omega

end Obligations.Audit.BookCurrency
