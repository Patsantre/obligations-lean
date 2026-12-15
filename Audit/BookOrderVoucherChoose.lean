import Audit.BookOrderVoucherReadout
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution

def cells (f : Nat → Bool) : Nat → List Portion
  | 0 => []
  | n+1 => if f n then ⟨n,n+1⟩ :: cells f n else cells f n

def pick : Nat → Nat → List (List Portion)
  | 0, k => if k = 0 then [[]] else []
  | _+1, 0 => [[]]
  | n+1, k+1 =>
    (if k+1 ≤ n then pick n (k+1) else []) ++
    (pick n k).map (fun xs => ⟨n,n+1⟩ :: xs)

def count (f : Nat → Bool) (n : Nat) := unitSum (fun u => if f u then 1 else 0) 0 n

theorem counted (f : Nat → Bool) (n : Nat) :
    count f n ≤ n ∧ cells f n ∈ pick n (count f n) ∧ (count f n = 0 → cells f n = []) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,.head _,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨le,m,z⟩ := ih
    have eq : count f (n+1) = count f n + (if f n then 1 else 0) := by
      simp only [count,unitSum,Nat.zero_add]
    simp only [eq,cells]
    cases f n with
    | true =>
      simp only [if_true]
      refine ⟨by omega,?_,fun h => False.elim h⟩
      rw [pick]
      exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ m)
    | false =>
      simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      refine ⟨by omega,?_,z⟩
      cases h : count f n with
      | zero => rw [pick,z h]; exact .head _
      | succ k =>
        rw [h] at m le
        rw [pick,if_pos le]
        exact List.mem_append_of_mem_left _ m

theorem cell_mem (f : Nat → Bool) (n : Nat) (p : Portion) :
    p ∈ cells f n ↔ ∃ u, u < n ∧ f u = true ∧ p = ⟨u,u+1⟩ := by
  induction n with
  | zero => simp [cells,Nat.not_lt_zero]
  | succ n ih =>
    rw [cells]
    have eq : p ∈ (if f n then (⟨n,n+1⟩ : Portion) :: cells f n else cells f n) ↔
        (f n = true ∧ p = ⟨n,n+1⟩) ∨ p ∈ cells f n := by cases f n <;> simp
    rw [eq,ih]
    constructor
    · rintro (⟨a,b⟩|⟨u,h,a,b⟩)
      · exact ⟨n,by omega,a,b⟩
      exact ⟨u,by omega,a,b⟩
    rintro ⟨u,h,a,b⟩
    by_cases e : u = n
    · subst u; exact .inl ⟨a,b⟩
    exact .inr ⟨u,by omega,a,b⟩

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
