import Audit.BookIntakeSeries
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open IndependentGuarantee BookBank
open IndependentGuarantee.GuaranteeResponse IndependentGuarantee.GuarantorLiability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/- Сравнение по всем полям документов и результатов банковского расчёта. -/
deriving instance DecidableEq for Obligation, ReservedPower, Expiry, IndependentGuarantee.Start, Validity, IndependentGuarantee.Terms
deriving instance DecidableEq for Presentation.Annex, Presentation.Packet, Presentation.Filing
deriving instance DecidableEq for Termination.Report, Termination.Position, Award, Examination.Payment, GuaranteeResponse.Route
deriving instance DecidableEq for Release.Book, Variation.Change, Variation.Message, Variation.Reach, Variation.Notice, Variation.Pending, Variation.Effective, Variation.Approval, Variation.State
end Obligations.Audit.BookFill.Intake
