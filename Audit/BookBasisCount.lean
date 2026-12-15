import Audit.BookBasisEvidence
namespace Obligations.Audit.BookBasis
open BookFill BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)

open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable (part objected intact yes : Bool) (seq : Sequence)

def unique {Z : Type} : List Z → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ unique xs

theorem mapped {Z Y : Type} (f : Z → Y) (inj : ∀ x y, f x = f y → x = y)
    (xs : List Z) (h : unique xs) : unique (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih h.2⟩
    intro m
    obtain ⟨y,b,e⟩ := List.mem_map.mp m
    exact h.1 (inj y x e ▸ b)

theorem cat {Z : Type} (xs ys : List Z) (a : unique xs) (b : unique ys)
    (apart : ∀ x ∈ xs, x ∉ ys) : unique (xs ++ ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    refine ⟨?_,ih a.2 (fun z u => apart z (.tail _ u))⟩
    intro m
    rcases (BookJointChoice.mem_cat ..).mp m with h|h
    · exact a.1 h
    exact apart x (.head _) h

theorem down_unique (n : Nat) : unique (BookJointAmounts.down n) := by
  induction n with
  | zero => exact ⟨by simp,trivial⟩
  | succ n ih =>
    refine ⟨?_,ih⟩
    intro h
    have := (BookJointAmounts.down_exact n (n+1)).mp h
    omega

theorem distinct105 (m : Mode) : unique (space m) := by
  have au : unique (awards m) := by
    cases m with
    | awaiting =>
      exact mapped (fun i : Nat => some (12+i)) (fun x y h => Nat.add_left_cancel (Option.some.inj h))
        _ (down_unique 27)
    | _ => exact ⟨by simp,trivial⟩
  have du : unique differences := by
    refine ⟨by simp,?_⟩
    exact mapped (fun i : Nat => some (i : Int)) (fun x y h => by have e := Option.some.inj h; omega)
      _ (down_unique 30)
  unfold space
  generalize awards m = xs at *
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    apply cat (differences.map fun d => (x,d)) (xs.bind fun a => differences.map fun d => (a,d))
      (mapped (fun d : Option Int => (x,d)) (fun _ _ e => congrArg Prod.snd e) _ du) (ih au.2)
    intro z b h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp b
    obtain ⟨a,g,t⟩ := BookJointChoice.bind_mem.mp h
    obtain ⟨_,_,e⟩ := List.mem_map.mp t
    exact au.1 ((show a = x from congrArg Prod.fst e) ▸ g)

theorem filterLength {Z : Type} (p : Z → Bool) (xs : List Z) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.filter,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le.step ih

theorem shorter {Z : Type} [DecidableEq Z] (x : Z) (xs : List Z) (m : x ∈ xs) :
    (xs.filter fun y => decide (y ≠ x)).length < xs.length := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      simp only [List.filter,ne_eq,not_true,Bool.false_eq_true,if_false,List.length_cons]
      exact Nat.lt_succ_of_le (filterLength ..)
    have le := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
    simp only [List.filter,decide_eq_true e,if_true,List.length_cons]
    exact Nat.succ_lt_succ le

theorem covering {Z : Type} [DecidableEq Z] (xs ys : List Z) (u : unique xs)
    (all : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have lt := shorter x ys (all x (.head _))
    have le := ih (ys.filter fun y => decide (y ≠ x)) u.2 (fun y b =>
      List.mem_filter.mpr ⟨all y (.tail _ b),decide_eq_true (fun e => u.1 (e ▸ b))⟩)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt le lt)

end Obligations.Audit.BookBasis
