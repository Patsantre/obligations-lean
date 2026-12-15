import Audit.BookPartRegisterCore
namespace Obligations.Audit.BookPartRegister
open PartialPerformance PartialPerformanceConsistency BookTerms
open Consistency Composition
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Step where
  amount : Nat
  accepted : Bool
  safe : Bool

def taken (s : Step) := if s.accepted then s.amount else 0
def credit (n : Nat) (s : Step) := min n (taken s)

def remaining (n : Nat) (s : Step) := n - credit n s

abbrev Record := Finding × Nat
abbrev Report := List Step → List Record

def trace (a : Bool) (p : Policy) (n : Nat) : List Step → List Record
  | [] => []
  | s :: ss =>
    let after := remaining n s
    (evaluate a p n s.amount s.safe,after) :: trace a p after ss

def valid (d : Division) (a : Bool) (p : Policy) (n : Nat) : List Step → List Record → Prop
  | [],[] => True
  | s :: ss,(z,m) :: rs =>
    justified d (rule a p) ⟨n,s.amount⟩ s.safe z ∧
    credit n s + m = n ∧ valid d a p m ss rs
  | _,_ => False

theorem bounded (n : Nat) (s : Step) : credit n s ≤ n := by
  exact Nat.min_le_left _ _

theorem traceExact (d : Division) (a : Bool) (p : Policy) (n : Nat)
    (ss : List Step) (rs : List Record) :
    valid d a p n ss rs ↔ rs = trace (enabled d a) p n ss := by
  induction ss generalizing n rs with
  | nil => cases rs <;> simp [valid,trace]
  | cons s ss ih =>
    cases rs with
    | nil => simp [valid,trace]
    | cons row rs =>
      rcases row with ⟨z,m⟩
      have h : credit n s + m = n ↔ m = remaining n s := by
        have b := bounded n s
        unfold remaining
        omega
      simp only [valid,evaluateExact,h,ih,trace,List.cons.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨⟨rfl,rfl⟩,rfl⟩
      rintro ⟨⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl,rfl⟩

def closing (n : Nat) : List Step → Nat
  | [] => n
  | s :: ss => closing (remaining n s) ss
def received (n : Nat) : List Step → Nat
  | [] => 0
  | s :: ss => credit n s + received (remaining n s) ss

theorem conserve (n : Nat) (ss : List Step) : received n ss + closing n ss = n := by
  induction ss generalizing n with
  | nil => simp [received,closing]
  | cons s ss ih =>
    rw [received,closing,Nat.add_assoc,ih]
    exact Nat.add_sub_of_le (bounded n s)

def tendered : List Step → Nat
  | [] => 0
  | s :: ss => taken s + tendered ss

def excess (n : Nat) : List Step → Nat
  | [] => 0
  | s :: ss => (taken s - n) + excess (remaining n s) ss

theorem money (n : Nat) (ss : List Step) : received n ss + excess n ss = tendered ss := by
  induction ss generalizing n with
  | nil => rfl
  | cons s ss ih =>
    have h := ih (remaining n s)
    rw [received,excess,tendered]
    have e : credit n s + (taken s - n) = taken s := by unfold credit; omega
    omega

theorem paidOff (n : Nat) (ss : List Step) :
    closing n ss = n - tendered ss := by
  induction ss generalizing n with
  | nil => rfl
  | cons s ss ih =>
    rw [closing,ih,tendered]
    unfold remaining credit
    omega

end Obligations.Audit.BookPartRegister
