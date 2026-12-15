import Audit.BookNamedBondCrossing
namespace Obligations.Audit.BookNamedBond
open Surety BookPrioritySheet BookChoiceGroups
open BookRemedyRegister (exampleFile)
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def portfolio (f : Formation) := {BookGuarantor.general with formation := f}

theorem portfolioForm (f : Formation) : (portfolio f).check = .ok () ↔ established f = true := by
  obtain ⟨oral,_,_,missing,offer⟩ := BookGuarantor.writings
  cases f with
  | writtenAgreement => exact iff_of_true rfl rfl
  | notAgreed => exact iff_of_false (fun h => by cases h) (by decide)
  | writtenOfferAccepted => exact iff_of_true offer rfl
  | oralAgreement => exact iff_of_false (fun h => by cases oral.symm.trans h) (by decide)
  | byLaw b =>
    cases b
    · exact iff_of_false (fun h => by cases missing.symm.trans h) (by decide)
    exact iff_of_true rfl rfl

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Archive" => common part objected intact yes seq 15 (exampleFile 6) none Bill single [] []

theorem forms105 (f : Formation) (n : Nat) :
    Archive (clear,reference f n) [] ↔ (portfolio f).check = .ok () ∧ n ≤ 2 := by
  rw [← decision105,portfolioForm,passes,Bool.and_eq_true]
  have good : audit 15 (exampleFile 6) none Bill single [] [] clear [] = true := by decide
  change (audit 15 (exampleFile 6) none Bill single [] [] clear [] = true ∧ _) ↔ _
  rw [and_iff_right good]
  simp [List.all_eq_true,usable,reference,and_comm]

def outsider := {reference .writtenAgreement 0 with signer := "Р"}

theorem mistaken105 :
    amount outsider = .ok 1500 ∧ claim outsider = .ok (some ⟨"Р","К",.perform 1500⟩) ∧
    ¬ Archive (clear,outsider) [] := by
  refine ⟨rfl,rfl,?_⟩
  rw [← decision105]
  decide

theorem examples105 :
    Archive (clear,reference .writtenAgreement 0)
      [(clear,reference .writtenOfferAccepted 2),(clear,reference (.byLaw true) 1)] ∧
    ¬ Archive (clear,reference .notAgreed 0) [] ∧
    ¬ Archive (clear,reference .oralAgreement 0) [] ∧
    ¬ Archive (clear,reference .writtenAgreement 3) [] ∧
    ¬ Archive (clear,reference .writtenAgreement 0) [(clear,reference (.byLaw false) 0)] ∧
    ¬ Archive (clear,reference .writtenAgreement 0) [(permitted,reference .writtenAgreement 0)] := by
  simp only [← decision105]
  decide

theorem boundary105 (n : Nat) :
    crossing part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      (clear,reference .writtenAgreement 0) [] ⟨.refused,n,false⟩ ↔ 0 < n ∧ n ≤ 500 := by
  rw [crossing105,and_iff_right (by decide)]
  simp [window]

end Obligations.Audit.BookNamedBond
