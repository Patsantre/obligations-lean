import Audit.TransferMultiCoverage

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

variable {face : Nat} (a : Account String P face) (n gross x : Nat)

/-- Реконструкция. Из признанной суммы погашается не более остатка.
x обозначает погашение у цедента, остальное относится к приобретателю. -/
def used := min n a.remaining
def low := used a n - a.holderBalance
def high := min (used a n) a.retained

def possible := ∃ y, x ≤ a.retained ∧ y ≤ a.holderBalance ∧ x + y = used a n

theorem interval : possible a n x ↔ low a n ≤ x ∧ x ≤ high a n := by
  unfold possible low high
  constructor
  · rintro ⟨y,h,k,e⟩
    omega
  rintro ⟨h,k⟩
  exact ⟨used a n - x,by omega,by omega,by omega⟩

theorem nonempty : low a n ≤ high a n := by
  have cap := a.withinRemaining
  unfold low high used Account.holderBalance
  omega

theorem unique_iff : (∀ i j, possible a n i → possible a n j → i = j) ↔
    a.retained = 0 ∨ a.holderBalance = 0 ∨ n = 0 ∨ a.remaining ≤ n := by
  have cap := a.withinRemaining
  have ord := nonempty a n
  simp only [interval]
  constructor
  · intro h
    have eq := h _ _ ⟨Nat.le_refl _,ord⟩ ⟨ord,Nat.le_refl _⟩
    simp only [low,high,used,Account.holderBalance] at eq ⊢
    omega
  intro h i j u v
  unfold low high used Account.holderBalance at u v
  unfold Account.holderBalance at h
  omega

def applyPart : Account String P face :=
  let b := (a.credit x true).credit (used a n - x)
  {b with otherUnapplied := b.otherUnapplied + (gross - used a n)}

theorem effects (ok : possible a n x) (le : n ≤ gross) :
    let b := applyPart a n gross x
    b.retained + x = a.retained ∧ b.holderBalance + (used a n - x) = a.holderBalance ∧
    b.remaining + used a n = a.remaining ∧ b.byPerformance = a.byPerformance + used a n ∧
    b.otherUnapplied + used a n = a.otherUnapplied + gross ∧
    b.byIdentity = a.byIdentity ∧ b.holder = a.holder ∧
    b.assigneeReceipts = a.assigneeReceipts ∧ b.atOld = a.atOld ∧ b.atAgents = a.atAgents := by
  obtain ⟨y,h,k,e⟩ := ok
  have cap := a.withinRemaining
  have ident := a.identityWithin
  have lim : used a n ≤ gross := Nat.le_trans (Nat.min_le_left ..) le
  unfold Account.holderBalance at k
  simp only [applyPart,Account.credit,Account.holderBalance,Account.byPerformance,
    if_true,Bool.false_eq_true,if_false]
  exact ⟨by omega,by omega,by omega,by omega,by omega,trivial,trivial,trivial,trivial,trivial⟩

theorem different (i j : Nat) (left : possible a n i) (right : possible a n j)
    (le : n ≤ gross) :
    applyPart a n gross i = applyPart a n gross j ↔ i = j := by
  constructor
  · intro eq
    have hi := (effects a n gross i left le).1
    have hj := (effects a n gross j right le).1
    rw [eq] at hi
    omega
  rintro rfl
  rfl

end Obligations.Audit.TransferShares
