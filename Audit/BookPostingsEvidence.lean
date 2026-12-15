import Audit.BookPostingsLimits
namespace Obligations.Audit.BookPostings
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)

variable (p e n : Nat)

theorem attainable :
    (∃ k, cash (file p e (some k)) = .ok (receipt p n)) ↔ n ≤ left p := by
  simp only [result_exact,fits]
  unfold left
  have le : charged p ≤ 100 := Nat.min_le_right ..
  constructor
  · rintro ⟨k,_,h,_⟩; omega
  intro h
  exact ⟨n + spent p e,by omega,by omega,Nat.le_refl _,Or.inr rfl⟩

theorem forced :
    (∀ k, spent p e ≤ k → cash (file p e (some k)) = .ok (receipt p n)) ↔
    cash (file p e none) = .ok (receipt p n) := by
  simp only [result_exact,fits]
  constructor
  · intro h
    have a := h (spent p e) (Nat.le_refl _)
    have b := h (spent p e + 1) (by omega)
    unfold charged at *
    omega
  rintro ⟨le,rfl⟩ k ok
  unfold charged
  omega

theorem excess (v : Option Nat) (h : 100 ≤ p) :
    cash (file p e v) = cash (file 100 e v) := by
  have eq : charged p = charged 100 := by unfold charged; omega
  rw [isolate,isolate]
  have same : finishCharge p = finishCharge 100 := by
    funext i
    simp only [finishCharge,receipt,left,eq]
  simp only [amount,same,left,spent,eq]

theorem creditor_balance (k : Nat) (ok : spent p e ≤ k) :
    charged p + cap p e k = min 100 (k-e) ∧
    charged p + left p = 100 ∧ p = charged p + (p-100) := by
  unfold spent charged at ok
  unfold cap left spent charged
  omega

theorem refinements (k : Nat) (h : 100 ≤ p) :
    cash (file p e (some k)) = cash (file p e none) ↔ 100 + e ≤ k := by
  rw [missing,if_pos h,result_exact]
  simp only [fits,spent,charged]
  omega

def checked (v : Option Nat) :=
  ∃ k, v = some k ∧ spent p e ≤ k ∧ p ≤ 100

theorem strict_exact (v : Option Nat) :
    checked p e v ∧ cash (file p e v) = .ok (receipt p n) ↔
      ∃ k, v = some k ∧ p ≤ 100 ∧ p + e ≤ k ∧ p + n = min 100 (k-e) := by
  rw [result_exact]
  constructor
  · rintro ⟨⟨k,rfl,le,h⟩,eq⟩
    simp only [fits,spent,charged] at le eq
    exact ⟨k,rfl,h,by omega,by omega⟩
  rintro ⟨k,rfl,h,le,eq⟩
  exact ⟨⟨k,rfl,by unfold spent charged; omega,h⟩,by simp only [fits,spent,charged]; omega⟩

end Obligations.Audit.BookPostings
