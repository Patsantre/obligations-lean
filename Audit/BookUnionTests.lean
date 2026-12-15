import Audit.BookAssignedTests
import Obligations.Confusion
namespace Obligations.Audit.BookUnion
open Confusion

def after {P : Type} [DecidableEq P] (u : Confusion.Union P) (p : P) :=
  if p ∈ u.predecessors then u.successor else p

theorem same {P : Type} [DecidableEq P] (u : Confusion.Union P) (a b : P) (diff : a ≠ b) :
    after u a = after u b ↔
      (a ∈ u.predecessors ∨ a = u.successor) ∧ (b ∈ u.predecessors ∨ b = u.successor) := by
  by_cases ha : a ∈ u.predecessors <;> by_cases hb : b ∈ u.predecessors <;>
    simp [after,ha,hb,diff,eq_comm]
  exact fun h k => diff (h.trans k.symm)

def ends (xs : List Nat) (a b : Nat) :=
  let u : Confusion.Union Nat := ⟨"u",.accession,xs,0,⟨BookStaff.time,.pending⟩⟩
  a != b && after u a == after u b

end Obligations.Audit.BookUnion
