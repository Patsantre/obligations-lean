import Audit.BookTraceLoanAllocatedExample
import Audit.BookTraceLoanAllocatedUniform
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

namespace Example.Shifted
set_option maxHeartbeats 1500000

def newBounds (c : Contract) :=
  (Allocated.ask (docs ()) c).map fun q => (minimum q,maximum q)

theorem split_bounds : newBounds splitDue = some (800,800) := by
  simp only [newBounds,Allocated.ask,Replay.capture,extractRequest,readShifted,decode_strip]
  rfl

theorem oldest_bounds : newBounds oldest = some (700,700) := by
  simp only [newBounds,Allocated.ask,Replay.capture,extractRequest,readShifted,decode_strip]
  rfl

end Example.Shifted

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
