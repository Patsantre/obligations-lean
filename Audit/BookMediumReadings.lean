import Audit.BookMediumRule
namespace Obligations.Audit.BookMedium
open CurrencyClause CurrencyPayment
variable {P A : Type}

open CurrencyConsistency
/- С. 74–76. Пробел в выборе способа платежа отделён от ошибки расчёта. -/
def needsInterpretation : Clause → Bool
  | .foreignDebtPaymentUnspecified .. => true
  | .foreignPayment _ .invalidButContractSurvivesUnperformed _ => true
  | _ => false

def answer (r : Reading) (s : Sale P A Price) (e : Evidence) (t : Clause) (n day : Nat) :=
  let result := some (request s (evidenceFor r e) t n day)
  match r with
  | .sarbash => if n ≠ 0 ∧ needsInterpretation t then none else result
  | .plenum54 => result

theorem gap (s : Sale P A Price) (e : Evidence) (t : Clause) (n day : Nat) :
    answer .sarbash s e t n day = none ↔ n ≠ 0 ∧ needsInterpretation t = true := by
  by_cases z : n = 0 <;> simp [answer,z]

theorem fallback (s : Sale P A Price) (e : Evidence) (code : String)
    (v : Valuation) (n day : Nat) :
    let equivalent := answer .plenum54 s e (.equivalent (.foreignCurrency code) v) n day
    answer .plenum54 s e (.foreignDebtPaymentUnspecified code v) n day = equivalent ∧
    answer .plenum54 s e (.foreignPayment code .invalidButContractSurvivesUnperformed v) n day =
      equivalent := by exact ⟨rfl,rfl⟩

theorem direct (r : Reading) (s : Sale P A Price) (e : Evidence) (code : String)
    (v : Valuation) (n day : Nat) :
    answer r s e (.foreignPayment code .permittedByLaw v) n day =
      some (.ok (Money.paymentDuty s.buyer s.seller (Amount.mk (.foreignCurrency code)) n)) := by
  cases r <;> simp [answer,needsInterpretation,permitted]

theorem unknown (r : Reading) (s : Sale P A Price) (e : Evidence) (code : String)
    (v : Valuation) (n day : Nat) (pos : n ≠ 0) :
    answer r s e (.foreignPayment code .undetermined v) n day =
      some (.error .foreignClauseUndetermined) := by
  cases r <;> simp [answer,needsInterpretation,pending _ _ _ _ _ _ pos]

theorem closed (r : Reading) (s : Sale P A Price) (e : Evidence) (t : Clause) (day : Nat) :
    answer r s e t 0 day = some (.ok none) := by
  cases r <;> simp [answer,request,claimOn,Nominal.whole,pure,Except.pure]

end Obligations.Audit.BookMedium
