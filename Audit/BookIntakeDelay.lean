import Audit.BookIntakeCourt
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open BookWork
variable (job : WorkCase Party)
local notation "F" => job.file
local notation "C" => job.contract
local notation "H" => job.hearing
local notation "I" => job.incident
set_option maxHeartbeats 600000

def dueTest {A : Type} (d : DatedDuty Party A) (day : Nat) :=
  decide (d.dueDay ≤ day) && match d.history with
    | .pending => true
    | .fulfilled e => decide (day < e.day)

theorem due_exact {A : Type} (d : DatedDuty Party A) (day : Nat) :
    dueTest d day = true ↔ d.DueAndOutstanding day := by
  cases h : d.history <;> simp [dueTest,DatedDuty.DueAndOutstanding,h]

def delayTest :=
  decide (job.file.requested < job.hearing.day) && dueTest (BookElection.hearing F H).obligation job.hearing.day &&
  decide ((atPoint F C H job.blocked (moment F 2)).toOption = some (expected false)) &&
  decide ((atPoint F C H job.blocked (moment F 3)).toOption = some (expected job.blocked)) &&
  decide ((atPoint F C H job.blocked (beforeHearing F H)).toOption = some (expected false))

theorem delay_exact : delayTest job = true ↔ delayFacts F C H job.blocked := by
  simp only [delayTest,delayFacts,Bool.and_eq_true,decide_eq_true_iff,due_exact,ok_option,and_assoc]

end Obligations.Audit.BookFill.Intake
