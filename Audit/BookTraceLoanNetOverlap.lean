import Audit.BookTraceLoanNetLaw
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

namespace Example.Overlap
set_option maxHeartbeats 3200000
def sets (b : Bool) :=
  let c := dueClaim day10
  let a := if b then 1600 else 1500
  {c with actions := c.actions ++ (termsAt day10 6 a (a+200)).actions}

def boundsAt (i : Bool) :=
  (Net.ask (forms1 ()) (sets i)).map fun x => (minimum x,maximum x)

theorem disjoint : LinkedCases.sample (sets true) = some (200,400,400,0) := by
  simp only [LinkedCases.sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem overlap : LinkedCases.sample (sets false) = some (200,400,300,0) := by
  simp only [LinkedCases.sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem new_disjoint : boundsAt true = some (400,400) := by
  simp only [boundsAt,Net.ask,Replay.capture,extractRequest,read1,decode_strip]
  rfl

theorem new_overlap : boundsAt false = some (300,300) := by
  simp only [boundsAt,Net.ask,Replay.capture,extractRequest,read1,decode_strip]
  rfl
end Example.Overlap

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
