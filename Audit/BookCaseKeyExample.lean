import Audit.BookCaseKeyOptions
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)

open BookSync (filing key file freeze history)
open BookCashBankTests (L over rates)

def otherLedger := L {over with id := "г-2"}
def otherAward := (BookBank.damages otherLedger rates).toOption.get (by rfl)
def otherBank : BankFile String :=
  ⟨otherLedger,"кандидат",rates,otherAward,50,none⟩

def second (n : Nat) (_ : Unit) : Desk.Form String Nat :=
  {filing n () with bank := otherBank}

theorem inspection : otherBank.check = true := by decide

theorem distinct : (fromForm (second 15 ())).bank ≠ primary.bank := by decide

theorem same_court : (fromForm (second 15 ())).court = primary.court := rfl


end Obligations.Audit.BookCaseKey
