import Audit.BookIntakeSecondary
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

def payTest :=
  priorityTest (BookWork.allocation F H job.flow) &&
  secondaryTest (request F H job.flow job.called) &&
  decide (stock F H job.flow + job.flow.paid = lossBy F job.quote job.spot job.method)

theorem pay_exact : payTest job = true ↔ BookWork.supported F H job.flow job.called := by
  simp only [payTest,Bool.and_eq_true,priority_exact,secondary_exact (request F H job.flow job.called) rfl,
    decide_eq_true_iff,and_assoc]
  rfl

def workTest :=
  let a := routeAt F C job.issuer job.route
  decide (job.hearing.day ≤ job.day) && delayTest job &&
  decide ((BookWork.result F C I).claim = BookWork.ref F C) &&
  decide (BookWork.liability F C I = .liable) &&
  available a.history a.cut a.knownThrough && payTest job

theorem work_exact : workTest job = true ↔ WorkOK job := by
  simp only [workTest,Bool.and_eq_true,decide_eq_true_iff,delay_exact,
    available_exact (routeAt F C job.issuer job.route),pay_exact,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,
    fun h => ⟨h.hearingDay,h.delay,h.same,h.liable,h.possible,h.paid⟩⟩

end Obligations.Audit.BookFill.Intake
