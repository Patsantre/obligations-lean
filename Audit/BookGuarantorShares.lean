import Audit.BookGuarantorLoss
import Audit.CoSuretyAllocation
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open PluralObligation RecourseAllocation RecourseAllocation.Reimbursement
open CoSuretyAllocation (Settlement)
variable {n face : Nat}
abbrev Shared (n face : Nat) := JointAccount (JointCoverage.whole (n := n) (face := face))

theorem bands (l u : Fin n → Nat) (total : Nat) :
    (∃ d : Division n total, ∀ i, l i ≤ d.amount i ∧ d.amount i ≤ u i) ↔
    (∀ i, l i ≤ u i) ∧ sumMembers n l ≤ total ∧ total ≤ sumMembers n u := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨fun i => Nat.le_trans (h i).1 (h i).2,
      d.covers ▸ sum_le l d.amount (fun i => (h i).1),
      d.covers ▸ sum_le d.amount u (fun i => (h i).2)⟩
  rintro ⟨h,a,b⟩
  have room := sum_remainder l u h
  obtain ⟨extra,rest,e,g,_⟩ := split_capacity (fun i => u i - l i) (total-sumMembers n l) (by omega)
  refine ⟨⟨fun i => l i + extra i,?_⟩,?_⟩
  · rw [sum_add l extra]; omega
  · intro i
    have := g i
    have := h i
    simp only
    omega

variable (a : Shared n face) (paid : Payments n n) (l u : Fin n → Nat)

def least (i : Fin n) :=
  if paidBy paid i = 0 then l i else max (l i) (a.outlay i + paidBy paid i)

def most (i : Fin n) :=
  if receivedBy paid i = 0 then u i else min (u i) (a.outlay i - receivedBy paid i)

theorem local_band (i : Fin n) (x : Nat) :
    (l i ≤ x ∧ x ≤ u i ∧ receivedBy paid i ≤ a.outlay i - x ∧ paidBy paid i ≤ x - a.outlay i) ↔
    receivedBy paid i ≤ a.outlay i ∧ least a paid l i ≤ x ∧ x ≤ most a paid u i := by
  unfold least most
  split <;> split <;> omega

end Obligations.Audit.BookGuarantor
