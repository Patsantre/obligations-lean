import Audit.BookIntakeExample
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Examples
open ChargeTests BookSanctionTests
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem example105 : complete (pair 15 17 17) (fun _ => false) sarbash :=
  (verdict_exact false 15 17 17).mp (by decide)

theorem frozen : ¬complete (pair 15 17 17) (fun _ => true) sarbash :=
  fun h => (by decide : verdict true 15 17 17 ≠ none) ((verdict_exact _ _ _ _).mpr h)

theorem bankConflict : ¬complete (pair 15 17 18) (fun _ => false) sarbash :=
  fun h => (by decide : verdict false 15 17 18 ≠ none) ((verdict_exact _ _ _ _).mpr h)

theorem impossibleBank : verdict false 15 31 17 = some (.inl false) := by decide
theorem tooEarly : passes (sample pending none none 300 6) = false := by decide
theorem exhausted : passes (sample pending none none 2000 8) = false := by decide

end Examples
end Obligations.Audit.BookFill.Intake
