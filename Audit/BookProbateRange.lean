import Audit.BookProbateAmount
namespace Obligations.Audit.BookProbate
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)

def upper (v : Nat) := min 80 (v-35)

theorem formula (v : Nat) : readAt (some v) =
    if v < 35 then .error .capacity else .ok (account (upper v)) := by
  rw [isolate]
  simp only [charge,StatutoryDebt.Holder.amount,Surety.Heir.available]
  split
  · rfl
  change Except.ok (finishCharge (upper v)) = Except.ok (account (upper v))
  unfold finishCharge account
  rw [Nat.zero_add,Nat.min_eq_right (show upper v ≤ 80 from Nat.min_le_left ..)]

theorem amount_exact (v : Option Nat) (n : Nat) :
    readAt v = .ok (account n) ↔
    ∃ k, v = some k ∧ 35 ≤ k ∧ ((n < 80 ∧ k = n + 35) ∨ (n = 80 ∧ 115 ≤ k)) := by
  cases v with
  | none => simp [unpriced]
  | some k =>
    rw [formula]
    simp only [Option.some.injEq,exists_eq_left']
    split
    · constructor
      · intro bad; contradiction
      rintro ⟨le,_⟩; omega
    rw [Except.ok.injEq]
    constructor
    · intro eq
      have a : some (upper k) = some n := congrArg StatutoryDebt.Balance.recoverable eq
      simp only [upper,Option.some.injEq] at a
      omega
    intro p
    exact congrArg account (by unfold upper; omega)

theorem paid_zero : readAt (some 35) = .ok ⟨.passed,some ⟨11,0⟩,80,some 0,[]⟩ := by rfl
theorem impossible : readAt (some 34) = .error .capacity := by rfl

theorem same_amount (a b : Nat) (ha : 35 ≤ a) (hb : 35 ≤ b) :
    readAt (some a) = readAt (some b) ↔ a = b ∨ 115 ≤ a ∧ 115 ≤ b := by
  rw [formula,formula,if_neg (by omega),if_neg (by omega),Except.ok.injEq]
  constructor
  · intro eq
    have a' : some (upper a) = some (upper b) := congrArg StatutoryDebt.Balance.recoverable eq
    simp only [upper,Option.some.injEq] at a'
    omega
  intro p
  exact congrArg account (by unfold upper; omega)

end Obligations.Audit.BookProbate
