import Audit.BookTraceLoanTimingLaw
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Example.LinkedCases
open Timing
set_option maxHeartbeats 4500000

def blank : Contract := {onDate with actions := []}

theorem empty_case : sample blank = some (0,0,0,0) := by
  simp only [sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem on_date_filtered : sample (project .afterLast onDate) = some (0,0,0,0) :=
  (congrArg sample (show project .afterLast onDate = blank from rfl)).trans empty_case

end Example.LinkedCases

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
