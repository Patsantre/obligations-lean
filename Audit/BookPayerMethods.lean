import Audit.BookPayerOffer
import Obligations.SubstitutePerformance
namespace Obligations.Audit.BookPayer
open Consistency Composition

open ThirdPartyPayment SubstitutePerformance PaymentAllocation RecipientPayment
variable {K P I : Type} {s : Sales K P I} {c : Case s}
variable (z : Setoff c) (d : Deposit c) (day : Nat)

/-- Реконструкция распространения специального основания на иные способы.
Она не приписывается примеру с оплатой удобрения. -/
def ready := (∃ k, z.declaration.day = some k ∧ k ≤ day) ∧ z.barred = false ∧ z.readyDay ≤ day
instance decReady : Decidable (ready z day) := by
  unfold ready
  cases z.declaration.day with
  | none => exact isFalse (fun ⟨⟨_,h,_⟩,_⟩ => nomatch h)
  | some k =>
    by_cases h : k ≤ day ∧ z.barred = false ∧ z.readyDay ≤ day
    · exact isTrue ⟨⟨k,rfl,h.1⟩,h.2⟩
    exact isFalse (fun ⟨⟨_,eq,le⟩,b⟩ => h ⟨Option.some.inj eq ▸ le,b⟩)

def offset (allow : Bool) : Option AmountOnDay :=
  if allow = true ∧ ready z day then some ⟨z.readyDay,min z.activeAmount c.total⟩ else none

def lodged (allow : Bool) :=
  if allow && d.ground != .none && decide (c.payableFrom ≤ d.lodged.day) &&
      d.outcome.creditVisible day then some d.lodged else none

theorem deposit_exact : lodged d day c.offer.mustAccept = d.eventAsOf day := rfl

theorem offset_exact : offset z day c.offer.mustAccept = z.eventAsOf day := by
  cases h : z.declaration.day with
  | none => simp [offset,ready,h,Setoff.eventAsOf]
  | some k =>
    simp [offset,ready,h,Setoff.eventAsOf,and_assoc,and_left_comm,and_comm]

theorem offset_difference (n : Bool) :
    offset z day (author c.offer n) ≠ z.eventAsOf day ↔
      author c.offer n ≠ c.offer.mustAccept ∧ ready z day := by
  rw [← offset_exact]
  by_cases r : ready z day <;> cases author c.offer n <;> cases c.offer.mustAccept <;>
    simp [offset,r]

theorem deposit_difference (n : Bool) :
    lodged d day (author c.offer n) ≠ d.eventAsOf day ↔
      author c.offer n ≠ c.offer.mustAccept ∧ d.ground ≠ .none ∧
      c.payableFrom ≤ d.lodged.day ∧ d.outcome.creditVisible day = true := by
  rw [← deposit_exact]
  cases author c.offer n <;> cases c.offer.mustAccept <;>
    simp [lodged,and_assoc] <;> split <;> simp_all

theorem return_cancels (allow : Bool) (k : Nat) (after : d.lodged.day ≤ k)
    (returned : d.outcome = .lawfullyReturned k after) (le : k ≤ day) :
    lodged d day allow = none := by
  simp [lodged,returned,DepositOutcome.creditVisible,Nat.not_lt_of_ge le]

end Obligations.Audit.BookPayer
