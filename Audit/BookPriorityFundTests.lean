import Audit.BookPriorityFundExact
namespace Obligations.Audit.BookPriorityFund
open ClaimTransfer
variable {K P : Type}
open Statutory

def proposal (right : Nat) : Proposal Nat Nat :=
  {id := 1,move := ⟨right,2,3,4,⟨5,0⟩⟩,route := .byLaw .suretyPayment true}

def receipt (right n : Nat) : Credit Nat Nat Nat :=
  ⟨9,1,right,10,4,3,1,⟨5,0⟩,100,some n⟩

def rows : Receipts Nat Nat Nat :=
  { entries := [receipt 11 80,receipt 12 70],completeThrough := some ⟨5,0⟩ }

theorem separate : rows.principal (proposal 11) 10 1 ⟨6,0⟩ = .ok 80 ∧
    rows.principal (proposal 12) 10 1 ⟨6,0⟩ = .ok 70 := by constructor <;> rfl

theorem conflict : ¬ ∃ k, k ≤ 100 ∧ Split [⟨90,80⟩,⟨90,70⟩] k := by
  rw [remainder]
  simp [total]

theorem compare : check [⟨90,60⟩,⟨90,30⟩] 100 = false ∧
    check [⟨90,60⟩,⟨30,30⟩] 100 = true ∧
    check [⟨90,60⟩,⟨90,40⟩] 100 = true := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookPriorityFund
