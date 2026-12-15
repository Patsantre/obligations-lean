import Audit.BookCapBank
namespace Obligations.Audit.BookCap
open IndependentGuarantee IndependentGuarantee.GuarantorLiability
variable {K P : Type}

def agrees (room : Nat) (xs : List Allocation) :=
  ∀ x ∈ xs, result x.claim (some (total xs - x.amount)) (.additional room)
    .absenceOfIntentProved = .ok x.amount

theorem same (room : Nat) (xs : List Allocation) :
    agrees room xs ↔ clears room xs := by
  simp only [agrees,bank_result,Except.ok.injEq,individual]

theorem exact_budget (room : Nat) (xs : List Allocation) :
    agrees room xs ↔ capped xs ∧ total xs = min room (demand (xs.map Allocation.claim)) := by
  rw [same,joint]

theorem bank_range (room : Nat) (x : Line) (others : List Line) (n : Nat) :
    (∃ ys, ys.map Allocation.claim = others ∧ agrees room (⟨x,n⟩::ys)) ↔
      min room (gross x + demand others) - demand others ≤ n ∧ n ≤ min room (gross x) := by
  simp only [same,range_iff]

def second : Line := ⟨80,70,0⟩

theorem simultaneous (n : Nat) :
    (∃ ys, ys.map Allocation.claim = [second] ∧ agrees 120 (⟨fault,n⟩::ys)) ↔
      40 ≤ n ∧ n ≤ 100 := by
  rw [bank_range]
  rfl

end Obligations.Audit.BookCap
