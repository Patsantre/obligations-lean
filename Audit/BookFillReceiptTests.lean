import Audit.BookFillReceiptCases
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy

theorem filing_dates (n : Nat) :
    (answer 300 500 partialSale [suit] n ↔ 400 ≤ n ∧ n ≤ 500) ∧
    (answer 300 500 partialSale [later] n ↔ n = 500) ∧
    (answer 700 300 majorSale [later] n ↔ n = 300) ∧
    (answer 1200 0 splitSale [later] n ↔ n = 0) ∧
    (answer 2200 0 excessSale [later] n ↔ n = 0) := by
  have bounds := answer_exact
  dsimp only at bounds
  rw [bounds _ _ _ _ minor,bounds _ _ _ _ minor,bounds _ _ _ _ major,
    bounds _ _ _ _ complete_sale,bounds _ _ _ _ surplus_sale]
  change ((400 ≤ n ∧ n ≤ 500) ↔ _) ∧ ((500 ≤ n ∧ n ≤ 500) ↔ _) ∧
    ((300 ≤ n ∧ n ≤ 300) ↔ _) ∧ ((0 ≤ n ∧ n ≤ 0) ↔ _) ∧ ((0 ≤ n ∧ n ≤ 0) ↔ _)
  omega

theorem computed_cases :
    claims limited (receive cappedOut 5 partialSale) endDate 8 [suit] = .error .filingScopeUnresolved ∧
    claims limited (receive cappedOut 5 partialSale) endDate 8 [later] =
      .ok (result cappedOut.file 500) ∧
    claims limited (receive cappedOut 5 majorSale) endDate 8 [later] =
      .ok (result cappedOut.file 300) ∧
    claims limited (receive cappedOut 5 splitSale) endDate 8 [later] =
      .ok (result cappedOut.file 0) ∧
    claims limited (receive cappedOut 5 excessSale) endDate 8 [later] =
      .ok (result cappedOut.file 0) :=
  ⟨by rfl,by rfl,by rfl,by rfl,by rfl⟩

theorem returns :
    (receive cappedOut 5 splitSale).file.balances 4 = .ok both ∧
    (receive cappedOut 5 splitSale).file.balances 5 = .ok ⟨0,800⟩ ∧
    (receive cappedOut 5 excessSale).file.balances 5 = .ok ⟨0,0⟩ ∧
    (receive cappedOut 5 excessSale).file.paid 5 = 1000 ∧
    Security.totalBy (receive cappedOut 5 excessSale).file.returnedToSurety 5 = 1000 :=
  ⟨by rfl,by rfl,by rfl,by rfl,by rfl⟩

end Obligations.Audit.BookFill.ChargeTests
