import Audit.BookTriggerCutsShared
namespace Obligations.Audit.BookTriggerCuts
open BookChoiceGroups PluralObligation BookPriorityClaim BookCreditorCuts
open BookTrigger BookDepositCuts Deposit
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def ask (d : Nat) (s : Bool) : Claim lease := ⟨delivered d,11,15,d+2,s⟩
def before : BookTriggerCuts.Log lease := [.status ⟨12,11,.failed⟩]
def base : BookTriggerCuts.Log lease :=
  [.exercise (ask 12 false) true,.exercise (ask 12 true) false,.status ⟨12,11,.failed⟩]
def late : BookTriggerCuts.Log lease :=
  [.exercise (ask 13 false) true,.exercise (ask 13 true) false,.status ⟨13,11,.evidenceMissing⟩]
def confirmed : Observation lease := .exercise (ask 13 true) true
def missingLater : Observation lease := .status ⟨15,11,.evidenceMissing⟩
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed []
local notation "Facts" => track reversed 20 []

theorem examples105 :
    Sheet base ∧ Sheet late ∧ Sheet [confirmed] ∧ Sheet [missingLater] ∧
    ¬ Sheet [confirmed,missingLater] ∧ ¬ Sheet [.exercise (ask 12 true) true] ∧
    Sheet before ∧ ¬ Sheet [.exercise (ask 14 false) true] ∧
    ¬ shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 pendingLog [] base ∧
    ¬ shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed [⟨some 11,none⟩] base := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (∀ u ∈ base, ∀ v ∈ base, Sheet [u,v]) ∧
    (∃ fs gs, agrees Facts fs before ∧ agrees Facts gs before ∧
      succeeds (ask 12 false) Facts fs ∧ ¬ succeeds (ask 12 false) Facts gs) ∧
    (∃ fs, agrees Facts fs base ∧ ¬ succeeds (ask 12 true) Facts fs) ∧
    (∀ fs, agrees Facts fs base → succeeds (ask 12 false) Facts fs) ∧
    (∀ fs, agrees Facts fs base →
      BookDepositCuts.first (fun now => 10 ≤ now ∧
        BookTrigger.result (Facts now) fs now 11 ≠ .failed) 13) := by
  have h := (examples105 part objected intact yes seq).1
  refine ⟨((pairs105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed [] base).mp h).2,?_,?_,?_,?_⟩
  · exact ((split105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed [] before (ask 12 false)).mp (by decide)).2
  · obtain ⟨fs,u,v⟩ := gap105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed [] base h (ask 12 false) (by simp [base,ask])
    exact ⟨fs,u,v.mpr (.inl (.inl (by decide)))⟩
  · apply (forced105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed [] base h (ask 12 false)).mpr
    exact (show succeeds (ask 12 false) Facts _ ↔ true = true from
      ((minimumExact ..).mp ((testExact ..).mpr h.2)) (.exercise (ask 12 false) true)
        (by simp [base])).mpr rfl
  intro fs m
  exact (recover105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] BookDepositCuts.blank [] true (12,15) none none 10 due dates BookPriorityClaim.requests mainLog early 0 reversed [] base h rfl rfl 11 13 (by decide) fs m).mpr (by decide)

end Obligations.Audit.BookTriggerCuts
