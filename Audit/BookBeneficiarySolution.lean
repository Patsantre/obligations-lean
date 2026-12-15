import Audit.BookBeneficiaryTests
namespace Obligations.Audit.BookBeneficiary
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L fixedAmount)
open Surety (Moment)
variable {K P : Type}

def rangeAt (paid loss : Nat) (xs : List Point) (n : Nat) : Option (Nat × Nat) :=
  let rows := anchors paid loss xs
  if n ≤ paid && xs.all (fun r => decide (r.reimbursed ≤ paid)) && check rows then
    some (lower rows n,upper rows n loss)
  else none

theorem range_iff (paid loss : Nat) (xs : List Point) (n b : Nat) :
    (∃ i, rangeAt paid loss xs n = some i ∧ i.1 ≤ b ∧ b ≤ i.2) ↔
      n ≤ paid ∧ (∀ r ∈ xs, r.reimbursed ≤ paid) ∧ ∃ f, consistent paid loss xs f ∧ f n = b := by
  by_cases time : n ≤ paid
  · rw [possible paid loss xs n b time]
    simp [rangeAt,time,check_iff,List.all_eq_true]
    constructor
    · rintro ⟨_,⟨⟨a,c⟩,rfl⟩,l,u⟩
      exact ⟨a,c,l,u⟩
    rintro ⟨a,c,l,u⟩
    exact ⟨_,⟨⟨a,c⟩,rfl⟩,l,u⟩
  simp [rangeAt,time]

theorem excessive : rangeAt 130 60 [⟨131,60⟩] 40 = none := by decide

end Obligations.Audit.BookBeneficiary
