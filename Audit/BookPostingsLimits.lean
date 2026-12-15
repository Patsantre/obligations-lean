import Audit.BookPostingsAmount
namespace Obligations.Audit.BookPostings
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)

variable (p e k n : Nat)
def cap := min (left p) (k - spent p e)

theorem truncate (h : n ≤ left p) : finishCharge p n = receipt p n := by
  unfold finishCharge
  rw [Nat.zero_add,Nat.min_eq_right h]
  rfl

theorem priced : cash (file p e (some k)) =
    if k < spent p e then .error .capacity else .ok (receipt p (cap p e k)) := by
  rw [isolate]
  simp only [amount,StatutoryDebt.Holder.amount,Surety.Heir.available]
  split
  · rfl
  change Except.ok (finishCharge p (cap p e k)) = _
  rw [truncate p (cap p e k) (Nat.min_le_left ..)]

theorem missing : cash (file p e none) =
    if 100 ≤ p then .ok (receipt p 0) else .error .valuation := by
  rw [isolate]
  simp only [amount,StatutoryDebt.Holder.amount,beq_iff_eq]
  have iff : left p = 0 ↔ 100 ≤ p := by unfold left charged; omega
  by_cases h : 100 ≤ p
  · rw [if_pos (iff.mpr h),if_pos h]
    exact congrArg Except.ok (truncate p 0 (Nat.zero_le _))
  rw [if_neg (mt iff.mp h),if_neg h]
  rfl

def fits (v : Option Nat) (n : Nat) :=
  match v with
  | none => 100 ≤ p ∧ n = 0
  | some k => spent p e ≤ k ∧ n + charged p ≤ 100 ∧ n + spent p e ≤ k ∧
      (n + charged p = 100 ∨ n + spent p e = k)

theorem result_exact (v : Option Nat) :
    cash (file p e v) = .ok (receipt p n) ↔ fits p e v n := by
  have inj (x y) : receipt p x = receipt p y ↔ x = y := by
    constructor
    · intro h
      exact Option.some.inj (congrArg StatutoryDebt.Balance.recoverable h)
    exact congrArg _
  cases v with
  | none =>
    rw [missing]
    split <;> simp_all [fits,inj,eq_comm] <;> omega
  | some k =>
    rw [priced]
    split
    · rename_i lt
      simp [fits,Nat.not_le.mpr lt]
    rw [Except.ok.injEq,inj]
    unfold cap left fits
    have le : charged p ≤ 100 := Nat.min_le_right ..
    simp only
    omega

theorem full_unknown : cash (file 110 15 none) = .ok (receipt 110 0) := by rfl
theorem full_short : cash (file 110 15 (some 114)) = .error .capacity := by rfl
theorem full_enough : cash (file 110 15 (some 115)) = .ok (receipt 110 0) := by rfl

end Obligations.Audit.BookPostings
