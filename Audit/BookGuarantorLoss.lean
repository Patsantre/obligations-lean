import Audit.BookGuarantorLimit
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def net (c : Collateral) := c.netSaleProceeds - c.aheadOfSurety

def protectedLoss (e : Impairment) (citizen : Bool) :=
  e.existedAtFormation = true ∧ e.attributableToCreditor = true ∧
  e.reasonableRelianceProved = true ∧ (citizen = true ∨ e.agreedWaiver = false)

theorem lost (e : Impairment) (citizen : Bool) (x : Nat) :
    e.release citizen x =
      if e.existedAtFormation && e.attributableToCreditor && e.reasonableRelianceProved &&
         (citizen || !e.agreedWaiver) then
        min (net e.original - net e.current) (x - net e.current)
      else 0 := by
  unfold Impairment.release Collateral.recoverable net
  split <;> omega

theorem positive (e : Impairment) (citizen : Bool) (x : Nat) :
    0 < e.release citizen x ↔ protectedLoss e citizen ∧
      net e.current < x ∧ net e.current < net e.original := by
  rw [lost]
  split
  next h =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true] at h
    have ok : protectedLoss e citizen := by simpa [protectedLoss,and_assoc] using h
    rw [and_iff_right ok]
    omega
  next h =>
    have no : ¬protectedLoss e citizen := by simpa [protectedLoss,and_assoc] using h
    simp [no]

theorem waiver (e : Impairment) (x : Nat) :
    ({e with agreedWaiver := true} : Impairment).release true x =
      ({e with agreedWaiver := false} : Impairment).release true x ∧
    ({e with agreedWaiver := true} : Impairment).release false x = 0 := by
  simp [Impairment.release]

theorem residual_mono (e : Impairment) (citizen : Bool) (x y : Nat) (h : x ≤ y) :
    x - e.release citizen x ≤ y - e.release citizen y ∧
    e.release citizen x ≤ e.release citizen y := by
  rw [lost,lost]
  split <;> omega

theorem stages (a b c x : Nat) (h : c ≤ b) (k : b ≤ a) :
    (min x a - min x b) + (min x b - min x c) = min x a - min x c := by omega

end Obligations.Audit.BookGuarantor
