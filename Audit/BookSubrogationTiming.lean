import Audit.BookGuarantorTests
import Audit.BookSalesSplit
namespace Obligations.Audit.BookSubrogation
open Surety BookFill.Sales
variable {K P : Type} [DecidableEq K] [DecidableEq P]

/-- Exhausted original claims cannot receive a second credit. -/
def pay (b : Balances) (n : Nat) : Balances :=
  ⟨b.originalCreditor - n,b.surety⟩

def junior (b : Balances) (sale early : Nat) :=
  (allocate (pay b early) sale).toSurety

theorem payout (b : Balances) (sale early : Nat) :
    junior b sale early = min b.surety (sale - (b.originalCreditor - early)) := by
  simp [junior,pay,allocate,Nat.min_comm]

theorem spread (b : Balances) (sale cash n : Nat) :
    (∃ early, early ≤ cash ∧ junior b sale early = n) ↔
      junior b sale 0 ≤ n ∧ n ≤ junior b sale cash := by
  simp only [payout]
  constructor
  · rintro ⟨x,h,rfl⟩
    omega
  rintro ⟨lo,hi⟩
  refine ⟨min cash (b.originalCreditor+n-sale),by omega,by omega⟩

theorem sensitive (b : Balances) (sale cash : Nat) :
    junior b sale 0 < junior b sale cash ↔
      0 < sale ∧ 0 < cash ∧ 0 < b.originalCreditor ∧ 0 < b.surety ∧
      b.originalCreditor < sale + cash ∧ sale < b.originalCreditor + b.surety := by
  simp only [payout]
  omega

theorem no_surplus (b : Balances) (sale early late : Nat)
    (accepted : late ≤ (allocate (pay b early) sale).remaining.originalCreditor) :
    junior b sale early = junior b sale (early+late) := by
  simp only [allocate,pay] at accepted
  simp only [payout]
  omega

theorem agreement (b : Balances) (sale n : Nat) :
    (∃ d, b.distribute sale (.agreed n) = .ok d) ↔
      junior b sale 0 ≤ n ∧ n ≤ min b.surety sale := by
  unfold Balances.distribute
  simp only [payout]
  split
  · simp [bind,Except.bind,throw,MonadExceptOf.throw]
    omega
  · simp [bind,Except.bind,pure,Except.pure]
    omega

theorem mimics (b : Balances) (sale n : Nat) :
    (∃ d, b.distribute sale (.agreed n) = .ok d) ↔
      ∃ early, early ≤ b.originalCreditor ∧ junior b sale early = n := by
  rw [agreement,spread,payout b sale b.originalCreditor]
  simp

end Obligations.Audit.BookSubrogation
