import Audit.BookAssetTests
namespace Obligations.Audit.BookBridge
open IndependentGuarantee.Cover BookRecourse BookBeneficiary

structure Case where
  paid : Nat
  conforms : Nat
  approved : Nat
  loss : Nat
  history : List Point
  burden : Nat

def entry (c : Case) (n : Nat) : Line := ⟨c.paid,c.conforms,c.approved,n⟩

variable (p : Share) (xs : List Line) (c : Case) (n : Nat)

def candidate := max (BookRecourse.lower p xs) (least p (entry c n))

def funded (k : Nat) := explains p xs k ∧ n ≤ covered p k (entry c n)

theorem minimum (k : Nat) (h : funded p xs c n k) :
    funded p xs c n (candidate p xs c n) ∧ candidate p xs c n ≤ k := by
  obtain ⟨a,b⟩ := h
  have l := ((all_rows ..).mp a).1
  rw [formula] at b
  have e : (entry c n).expected = n := rfl
  have m : least p (entry c n) ≤ k := by
    unfold least target own
    split <;> omega
  have u : candidate p xs c n ≤ k := by unfold candidate; omega
  refine ⟨⟨down p xs _ k a (Nat.le_max_left ..) u,?_⟩,u⟩
  rw [formula]
  unfold candidate least target own
  split <;> omega

def budget :=
  let k := candidate p xs c n
  BookRecourse.check p xs k && decide (n ≤ covered p k (entry c n))

theorem budget_iff : budget p xs c n = true ↔ ∃ k, funded p xs c n k := by
  simp only [budget,Bool.and_eq_true,BookRecourse.check_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨k,h⟩ => (minimum p xs c n k h).1⟩

end Obligations.Audit.BookBridge
