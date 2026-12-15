import Audit.BookBankGapLedger
import Audit.BookCashBankTests
namespace Obligations.Audit.BookBankGap
open Consistency Composition Paragraphs RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
open Surety (Moment)

def unresolved : Case :=
  ⟨⟨⟨3,3,0⟩,3,none⟩,⟨10,8,2,some 4,.unresolved,1⟩,⟨8,0⟩,⟨8,0⟩,rfl,
    ⟨show 3 ≤ 3+3+0 by decide,by intro _ bad; contradiction⟩⟩

theorem two_intervals (delta : Int) :
    works (refs unresolved) (plan unresolved (some delta)) (fun b => b = input unresolved) sarbash ↔
      (-11 ≤ delta ∧ delta ≤ -8) ∨ (-3 ≤ delta ∧ delta ≤ 0) := by
  rw [← test_exact]
  simp only [passes,within,Bool.or_eq_true,decide_eq_true_iff]
  change ((0 : Int) ≤ delta + 3 ∧ delta + 3 ≤ 3) ∨
    (0 ≤ delta + 11 ∧ delta + 11 ≤ 3) ↔ _
  omega

example : passes unresolved (-11) = true ∧ passes unresolved (-8) = true ∧
    passes unresolved (-6) = false ∧ passes unresolved (-3) = true ∧
    passes unresolved 0 = true ∧ passes unresolved 1 = false := by decide

def fixedShares : Case :=
  {unresolved with
    loss := ⟨⟨3,3,0⟩,3,some ⟨2,1,0⟩⟩,
    admissible := by
      refine ⟨show 3 ≤ 3+3+0 by decide,?_⟩
      intro s h
      cases h
      exact ⟨rfl,show 2 ≤ 3 by decide,show 1 ≤ 3 by decide,Nat.le_refl _⟩}

example : passes fixedShares (-9) = true ∧ passes fixedShares (-1) = true ∧
    passes fixedShares (-8) = false ∧ passes fixedShares (-2) = false := by decide

open BookCashBankTests
def actual : Case := fromLedger (L over) award2 50 none (show 50 ≤ 450 by decide)
  (by intro _ bad; contradiction)

theorem actual_range (delta : Int) :
    works (refs actual) (plan actual (some delta)) (fun b => b = input actual) sarbash ↔
      0 ≤ delta ∧ delta ≤ 30 := by
  rw [← test_exact]
  simp only [passes,within,Bool.or_eq_true,decide_eq_true_iff]
  change ((0 : Int) ≤ delta + 0 ∧ delta + 0 ≤ 30) ∨
    (0 ≤ delta + 0 ∧ delta + 0 ≤ 30) ↔ _
  simp

theorem actual_read (o : Field → Int) :
    possible actual (some 17) sarbash o ↔ o = sheet ⟨17,33,0⟩ (0,0) := by
  have witness : possible actual (some 17) sarbash (sheet ⟨17,33,0⟩ (0,0)) := by
    refine (range_exact ..).mpr ⟨⟨17,33,0⟩,(0,0),⟨?_,?_,?_⟩,rfl⟩
    · exact ⟨⟨rfl,show 17 ≤ 30 by decide,show 33 ≤ 420 by decide,Nat.le_refl _⟩,
        by intro _ bad; contradiction⟩
    · exact (endpoints actual _).mpr ⟨true,rfl⟩
    · intro d eq; cases eq; rfl
  refine ⟨fun h => ?_,by rintro rfl; exact witness⟩
  exact ledger_unique (L over) award2 50 none check2.2.2.2.2.2.2.2 17 sarbash
    (show 50 ≤ 450 by decide) (by intro _ bad; contradiction) _ _ h witness

end Obligations.Audit.BookBankGap
