import Audit.BookCascadeLaw
namespace Obligations.Audit.BookCascade
open BookRefund BookImpute
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Fraction where
  id : String
  numerator : Nat
  denominator : Nat
  deriving DecidableEq, Repr

def indivisible (b : Amounts) (den used : Nat) : List String → Option Fraction
  | [] => none
  | i::is => if den ∣ used*b i then indivisible b den used is else some ⟨i,used*b i,den⟩

def issue (b : Amounts) : Groups → Nat → Option Fraction
  | [],_ => none
  | g::gs,p =>
    let d := total (g.map b)
    match indivisible b d (min p d) g with
    | some f => some f
    | none => issue b gs (p-d)

variable (b : Amounts) (gs : Groups) (p : Nat)
theorem clear_group (g : List String) (d u : Nat) :
    indivisible b d u g = none ↔ fits d u (g.map b) := by
  induction g with
  | nil => simp [indivisible,fits]
  | cons i g ih =>
    rw [indivisible]
    by_cases h : d ∣ u*b i <;> simp [h,ih,fits]

theorem clean : issue b gs p = none ↔ integral (view b gs) p := by
  induction gs generalizing p with
  | nil => exact iff_of_true rfl trivial
  | cons g gs ih =>
    change _ ↔ fits (total (g.map b)) (min p (total (g.map b))) (g.map b) ∧
      integral (view b gs) (p - total (g.map b))
    rw [issue,← clear_group,← ih]
    dsimp only
    cases indivisible b (total (g.map b)) (min p (total (g.map b))) g <;> simp

theorem impossible (ok : distinct (keys gs)) :
    issue b gs p ≠ none ↔ ¬ ∃ x, lawful b gs p x := by
  unfold Ne
  simp only [allocation _ _ _ _ ok,clean]
  simp

theorem fault_group (d u : Nat) (g : List String) (f : Fraction)
    (h : indivisible b d u g = some f) :
    f.id ∈ g ∧ f.numerator = u*b f.id ∧ f.denominator = d ∧ ¬ d ∣ f.numerator := by
  induction g with
  | nil => contradiction
  | cons i g ih =>
    rw [indivisible] at h
    split at h
    · obtain ⟨m,a⟩ := ih h
      exact ⟨.tail _ m,a⟩
    rename_i no
    cases h
    exact ⟨.head _,rfl,rfl,no⟩

theorem fault (f : Fraction) (h : issue b gs p = some f) :
    f.id ∈ keys gs ∧ 0 < f.denominator ∧ ¬ f.denominator ∣ f.numerator := by
  induction gs generalizing p with
  | nil => contradiction
  | cons g gs ih =>
    rw [issue] at h
    dsimp only at h
    split at h
    · rename_i a e
      cases h
      obtain ⟨m,eq,d,no⟩ := fault_group _ _ _ _ _ e
      refine ⟨List.mem_append_of_mem_left _ m,?_,by rw [d]; exact no⟩
      rw [d]
      apply Nat.pos_of_ne_zero
      intro bad
      have z : total (g.map b) = 0 := by omega
      simp [z,eq] at no
    obtain ⟨m,v⟩ := ih _ h
    exact ⟨List.mem_append_of_mem_right _ m,v⟩

end Obligations.Audit.BookCascade
