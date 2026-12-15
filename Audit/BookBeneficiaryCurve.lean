import Audit.BookBeneficiaryAmounts
namespace Obligations.Audit.BookBeneficiary
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L fixedAmount)
open Surety (Moment)
variable {K P : Type}

structure Point where
  reimbursed : Nat
  attributable : Nat
  deriving DecidableEq

def fits (a b : Point) :=
  a.attributable ≤ b.attributable + (a.reimbursed - b.reimbursed)

def compatible (xs : List Point) :=
  ∀ a ∈ xs, ∀ b ∈ xs, fits a b

def allowed (f : Nat → Nat) :=
  ∀ n m, f n ≤ f m + (n-m)

def extendsRows (f : Nat → Nat) (xs : List Point) :=
  ∀ p ∈ xs, f p.reimbursed = p.attributable

def lower : List Point → Nat → Nat
  | [],_ => 0
  | a::xs,n => max (a.attributable - (a.reimbursed - n)) (lower xs n)

theorem lower_le (xs : List Point) (n b : Nat) :
    lower xs n ≤ b ↔ ∀ a ∈ xs, a.attributable ≤ b + (a.reimbursed - n) := by
  induction xs with
  | nil => simp [lower]
  | cons a xs ih =>
    simp [lower,Nat.max_le,ih]
    intro _
    omega

theorem lower_allowed (xs : List Point) : allowed (lower xs) := by
  intro n m
  rw [lower_le]
  intro a ha
  have one := (lower_le xs m _).mp (Nat.le_refl _) a ha
  omega

theorem lower_min (xs : List Point) (f : Nat → Nat) (hf : allowed f) (h : extendsRows f xs)
    (n : Nat) : lower xs n ≤ f n := by
  rw [lower_le]
  intro a ha
  rw [← h a ha]
  exact hf _ _

theorem interpolates (xs : List Point) (h : compatible xs) : extendsRows (lower xs) xs := by
  intro a ha
  have lo := (lower_le xs a.reimbursed _).mp (Nat.le_refl _) a ha
  have hi := (lower_le xs a.reimbursed a.attributable).mpr (fun b hb => h b hb a ha)
  omega

theorem curve_iff (xs : List Point) :
    (∃ f, allowed f ∧ extendsRows f xs) ↔ compatible xs := by
  constructor
  · rintro ⟨f,h,e⟩ a ha b hb
    unfold fits
    rw [← e a ha,← e b hb]
    exact h _ _
  intro h
  exact ⟨_,lower_allowed xs,interpolates xs h⟩

end Obligations.Audit.BookBeneficiary
