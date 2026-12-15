import Audit.BookSiteTests
import Audit.BookFXPolicy
namespace Obligations.Audit.BookFX
open Consistency Composition

open CurrencyClause CurrencyPayment CurrencyConsistency BookCurrency

open BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
variable (y : Block.values (tillBlock counter))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

structure Scenario where
  policy : Policy
  evidence : Evidence

def rateAt (s : Scenario) := select s.policy s.evidence (.conventional "А") 1

def matchesCounter (s : Scenario) :=
  ∃ r, rateAt s = some r ∧ same r BookUseTests.ratio

def compatible (s : Scenario) :=
  ∃ r, rateAt s = some r ∧
    (Nominal.whole 900).quote r .exact = (y .currency).2.2.rubles ∧
    ∃ z, Balance.credit ⟨.whole 900,0⟩ ⟨.rubles,r,.exact⟩ ⟨.rubles,100⟩ = .ok z ∧
      z.outstanding.quote r .exact = .ok (y .fee).result.remaining.principal ∧ z.excess = 0

theorem counter_rate (r : Rate) :
    (Nominal.whole 900).quote r .exact = .ok 2100 ↔ same r BookUseTests.ratio := by
  rw [exact_at]
  change 900*r.paymentUnits = 2100*(r.debtUnits*1) ↔ r.paymentUnits*3 = 7*r.debtUnits
  omega

theorem counter_iff
    (h : Block.solved T BookReadings.sarbash (tillBlock counter) (tillSource counter) y)
    (s : Scenario) : compatible y s ↔ matchesCounter s := by
  obtain ⟨_,_,_,_,_,remaining,opening,_⟩ := counter_test y h
  unfold compatible
  rw [remaining,opening]
  constructor
  · rintro ⟨r,a,b,_⟩
    exact ⟨r,a,(counter_rate r).mp b⟩
  rintro ⟨r,a,b⟩
  have q := (counter_rate r).mpr b
  exact ⟨r,a,q,credit ⟨.whole 900,0⟩ ⟨.rubles,r,.exact⟩ 2100 100 q⟩

end Obligations.Audit.BookFX
