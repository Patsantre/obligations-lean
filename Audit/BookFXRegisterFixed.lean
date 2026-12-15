import Audit.BookFXRegisterRange
namespace Obligations.Audit.BookFXRegister
open CurrencyClause CurrencyPayment CurrencyConsistency
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable (r : Reading) (w : Days) (e : Evidence) (n : Nat)
theorem nominalRubles :
    constantQuote r ⟨.rubles,n,e⟩ w = some (amount .rubles n) := by
  apply (constantExact ..).mpr
  intro d _
  rw [quoteExact]
  cases n <;> rfl

theorem nominalForeign (c : String) (v : Valuation) :
    constantQuote r ⟨.foreignPayment c .permittedByLaw v,n,e⟩ w =
      some (amount (.foreignCurrency c) n) := by
  apply (constantExact ..).mpr
  intro d _
  rw [quoteExact]
  cases n <;> rfl

def indexed (e : Evidence) (u : DebtUnit) (n : Nat) : Terms :=
  ⟨.equivalent u {},n,e⟩

theorem positiveAmount (k x : Nat) (pos : 0 < x) :
    amount .rubles k = .pay .rubles x pos ↔ k = x := by
  by_cases h : 0 < k
  · simp [amount,h]
  simp [amount,h]
  omega

theorem pricedAt (u : DebtUnit) (nz : n ≠ 0) (d x : Nat) (pos : 0 < x) :
    quote .sarbash (indexed e u n) d = .pay .rubles x pos ↔
    ∃ a : Rate, e.official u d = .centralBank a ∧ n*a.paymentUnits = x*a.debtUnits := by
  change (if n = 0 then Quote.noClaim else equivalent .sarbash e u {} n d) = _ ↔ _
  rw [if_neg nz,equivalent,if_neg nz,selectedExact]
  change (match BookFX.select {} e u d with
    | none => Quote.issue .rateEvidenceMissing
    | some rate =>
      match (Nominal.whole n).quote rate .exact with
      | .error i => Quote.issue i | .ok k => amount .rubles k) = _ ↔ _
  have relation (a : Rate) :
      (Nominal.whole n).quote a .exact = .ok x ↔ n*a.paymentUnits = x*a.debtUnits := by
    simp only [BookFX.exact_at,Nominal.whole,Nat.mul_one]
  simp only [← BookFX.defaults,← relation]
  cases BookFX.select {} e u d with
  | none => simp
  | some a =>
    simp only [Option.some.injEq,exists_eq_left']
    cases (Nominal.whole n).quote a .exact with
    | error i => simp
    | ok y => simp [positiveAmount _ _ pos]

theorem constantRate (u : DebtUnit) (nz : n ≠ 0) (x : Nat) (pos : 0 < x) :
    constantQuote .sarbash (indexed e u n) w = some (.pay .rubles x pos) ↔
    ∀ d, inside w d → ∃ a : Rate, e.official u d = .centralBank a ∧
      n*a.paymentUnits = x*a.debtUnits := by
  rw [constantExact]
  simp only [answerExact,injective,pricedAt e n u nz _ x pos]

theorem fixedDay (u : DebtUnit) (src : Source) (d : Nat) (rounding : Rounding) :
    let t := Terms.mk (.equivalent u ⟨src,fun _ => d,rounding⟩) n e
    constantQuote r t w = some (quote r t w.first) := by
  intro t
  apply (constantExact ..).mpr
  intro i _
  rw [quoteExact]
  cases r <;> cases src <;> rfl

end Obligations.Audit.BookFXRegister
