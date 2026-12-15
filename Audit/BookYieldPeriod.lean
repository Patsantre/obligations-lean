import Audit.BookFXTests
namespace Obligations.Audit.BookYield
open Consistency Composition InterestForUse UseInterestConsistency
open BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Facts where
  both : Bool
  excluded : Bool
  refinancing : Option Nat
  specific : Option Nat := none

def primary (f : Facts) : WireTransferParagraphs.UseTerms :=
  ⟨0,.original f.both f.excluded,fun _ => ⟨.common,f.refinancing,none,f.specific⟩,
    .noClause,.agreedHalfUp⟩

def assess (f : Facts) :=
  BookUse.input BookPaymentLiabilityTests.h BookUseTests.previous (primary f) BookUseTests.row

def amount (k : Nat) :=
  (add (.whole 0) (dailyAmount 2100 k .common)).quote .one .agreedHalfUp

def fits (f : Facts) := f.both = true ∧ f.excluded = false ∧
  ∃ k, (f.specific.orElse fun _ => f.refinancing) = some k ∧ amount k = .ok 20

theorem charges (f : Facts) : accrued (assess f).history 1 = .ok 20 ↔ fits f := by
  obtain ⟨b,e,r,s⟩ := f
  cases b <;> cases e
  all_goals try exact iff_of_false (by change Except.ok (ε := Issue) 0 = .ok 20 → False; simp) (by simp [fits])
  simp only [fits,true_and]
  cases s with
  | some k =>
    change (match amount k with
      | .ok n => Except.ok (ε := Issue) n
      | .error _ => .error .roundingNeeded) = .ok 20 ↔ _
    simp [Option.orElse]
    cases amount k <;> simp
  | none =>
    cases r with
    | none => exact iff_of_false (by change Except.error (ε := Issue) .rateMissing = Except.ok 20 → False; simp) (by simp [Option.orElse])
    | some k =>
      change (match amount k with
        | .ok n => Except.ok (ε := Issue) n
        | .error _ => .error .roundingNeeded) = .ok 20 ↔ _
      simp [Option.orElse]
      cases amount k <;> simp

theorem interval (k : Nat) : amount k = .ok 20 ↔ 33893 ≤ k ∧ k ≤ 35630 := by
  let a := dailyAmount 2100 k .common
  change (add (.whole 0) a).quote .one .agreedHalfUp = .ok 20 ↔ _
  unfold InterestForUse.add
  rw [BookCurrency.reduce_quote]
  simp only [CurrencyClause.Nominal.whole,Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.one_mul,
    CurrencyClause.Rate.one]
  have h := BookCurrency.quote_iff a CurrencyClause.Rate.one .agreedHalfUp 20
  simp only [CurrencyClause.Rate.one,Nat.mul_one,Nat.one_mul] at h
  rw [← h]
  simp only [a,dailyAmount,dailyAmountAtRate]
  rw [BookCurrency.reduce_quote]
  simp only [BookCurrency.quoted,CurrencyClause.Rate.one,CurrencyClause.Nominal.whole]
  omega

theorem limits (f : Facts) :
    fits f ↔ f.both = true ∧ f.excluded = false ∧
      ∃ k, (f.specific.orElse fun _ => f.refinancing) = some k ∧ 33893 ≤ k ∧ k ≤ 35630 := by
  simp only [fits,interval]

end Obligations.Audit.BookYield
