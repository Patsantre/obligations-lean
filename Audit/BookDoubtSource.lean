import Audit.BookDoubtAuthor
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open Consistency BookFill BookBankGap
open BookCashBankTests (snd2 check2 rates award2)
local notation "G" => guarantee String
local notation "Old" => guaranteeSource ledger105 "кандидат" snd2.review (snd2.suspension.get (by rfl))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "R" => BookReadings.sarbash

def demandData := {BookBank.demandCase ledger105 true with
  history := IndependentGuaranteeConsistency.History.mk (BookBank.terms ledger105) file.caseData (BookBank.ask ledger105)}
def packetData := {BookBank.packetCase ledger105 with
  history := {(BookBank.packetCase ledger105).history with file := file, raw := BookAnnex.packet}}
def response := ((handle file (sent true true) resume).toOption.join).get (by rfl)
def holdData := BookBank.holdCase ledger105 resume response.review (response.suspension.get (by rfl))
def revised : (G).Source := {Old with facts := fun
  | .call => demandData.history
  | .packet => packetData.history
  | .hold => holdData.history
  | i => (Old).facts i}

theorem ready : (G).valid T R revised := by
  have h := (guarantee_read ledger105 "кандидат" rates award2 snd2.review
    (snd2.suspension.get (by rfl)) T R check2 rfl rfl).1
  intro i
  cases i
  · exact h .call
  · exact h .revision
  · exact h .assign
  · exact h .release
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact h .ending
  exact h .cover

end Obligations.Audit.BookDoubt
