import Audit.BookCoherenceExample
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
variable (t : BookSanctions.Terms String String)
local notation "Q" => ctx t
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


open Origin
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq


variable (x : Option Nat) (gap : Option Int)

def admittedDifference : Option Int → Prop
  | none => True
  | some delta => 0 ≤ delta ∧ delta ≤ 30

theorem difference_exact :
    bankOK BookBankGap.actual gap = true ↔ admittedDifference gap := by
  cases gap with
  | none => exact iff_of_true rfl trivial
  | some delta =>
    exact (BookBankGap.test_exact BookBankGap.actual delta sarbash).trans
      (BookBankGap.actual_range delta)

theorem registered105 :
    scenario105 policy part objected intact yes seq x gap ↔
      x = some 16 ∧ admittedDifference gap := by
  rw [scenario_exact _ _ _ _ _ _ _ _ (.inr (.inr rfl)) checked,
    Origin.check_exact _ _ checked, BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl,
    difference_exact]

theorem pending_range105 :
    scenario105 pending part objected intact yes seq x gap ↔
      (∃ n, x = some n ∧ 12 ≤ n ∧ n ≤ 39) ∧ admittedDifference gap := by
  rw [scenario_exact _ _ _ _ _ _ _ _ (.inl rfl) BookSanctionTests.before,
    Origin.check_exact _ _ BookSanctionTests.before, difference_exact,
    BookSanctions.unfiled _ BookSanctionTests.before rfl]
  apply and_congr_left
  intro _
  cases x with
  | none => simp; exact fun h => h
  | some n => simp; rfl

theorem minimum_gap105 :
    scenario105 tiny part objected intact yes seq x gap ↔
      x = none ∧ admittedDifference gap := by
  rw [scenario_exact _ _ _ _ _ _ _ _ (.inr (.inl rfl)) tiny_ok,
    Origin.check_exact _ _ tiny_ok, difference_exact, BookSanctions.unfiled _ tiny_ok rfl]
  apply and_congr_left
  intro _
  cases x
  · exact iff_of_true trivial rfl
  exact iff_of_false (fun h => h) (by intro h; cases h)

end Obligations.Audit.BookFill.ChargeTests
