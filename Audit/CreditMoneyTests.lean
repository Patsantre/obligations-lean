import Audit.CreditMoneySearch
import Audit.CreditOperationTests

namespace Obligations.Audit.CreditMoneyTests
open CreditMoney CreditMoneyBook CreditMoneySearch CreditOperationTests
open BatchCounterExample (loan)
open BatchCounterLater (vs)
open BatchCounterCreditMix (final)
open PaymentDischargeConsistency Consistency

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def t : Surety.Moment := ⟨9,0⟩

theorem mixed_rejected (other : Nat) :
    ¬ ∃ o, o ∈ search t 375 100 other 25 350 75 := by
  obtain ⟨c,hist,cap⟩ : ∃ c, final.history loan.target t t = .ok c ∧ capacity c t = 375 := by
    exact ⟨_,rfl,rfl⟩
  rw [CreditMoneySearch.exact,← cap]
  have h := CreditMoneyBook.compare final loan.target t vs connection c _ 350 75 other
    hist mixed.1 BatchCounterCreditMix.distribution.2.2 mixed.2
  exact fun w => (by decide : ¬ (350 = 0 ∨ 75 = 0)) (h.mp w)

theorem whole_debt (other : Nat) :
    ∃ o, o ∈ search t 375 100 other 100 275 0 :=
  (CreditMoneySearch.exact ..).mpr (canonical t 375 100 other)

theorem full_payment (other : Nat) :
    ∃ o, o ∈ search t 375 500 other 375 0 125 :=
  (CreditMoneySearch.exact ..).mpr (canonical t 375 500 other)

theorem zero_payment (other : Nat) :
    ∃ o, o ∈ search t 375 0 other 0 375 0 :=
  (CreditMoneySearch.exact ..).mpr (canonical t 375 0 other)

theorem executed :
    search t 375 100 90 25 350 75 = [] ∧
    (search t 375 100 90 100 275 0).length = 1 ∧
    (search t 375 500 90 375 0 125).length = 1 := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.CreditMoneyTests
