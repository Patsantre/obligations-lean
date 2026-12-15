import Audit.BookIntakeReading
import Audit.BookIntakeTests
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Examples
open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem no_import_from_plenum : ¬complete (pair 15 17 17) (fun _ => false) plenum54 := by
  intro alt
  exact (by decide : sarbash ≠ plenum54) (unique_reading _ _ _ false example105 alt)

theorem no_gap_filling : ¬complete (pair 15 17 17) (fun _ => false) {sarbash with keepMinimum := true} := by
  intro alt
  exact (by decide : sarbash ≠ {sarbash with keepMinimum := true})
    (unique_reading _ _ _ false example105 alt)

theorem refuse_wrong_reading :
    checkReading (pair 15 17 17) (fun _ => false) [false,true] plenum54 = false := by decide

def firstCase := pair 15 17 17 false
theorem premature : passes {firstCase with job := {firstCase.job with day := 0}} = false := by decide
theorem wrongBalance : passes {firstCase with job := {firstCase.job with called := 5000}} = false := by decide
theorem noRival :
    passes {firstCase with fin := {firstCase.fin with rival := firstCase.fin.account.key.creditor}} = false := by decide

end Examples
end Obligations.Audit.BookFill.Intake
