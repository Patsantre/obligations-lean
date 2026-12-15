import Audit.BookTraceLoanLinkedLaw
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
set_option maxHeartbeats 4500000
def day7 : Obligations.Surety.Deadline.Date := ⟨1,1,7,by decide⟩
def mixed : Contract :=
  {reminder with duration := .fixed day7,actions := reminder.actions ++
    [⟨1,⟨⟨7,1⟩,.court,⟨1500,1700⟩⟩⟩]}

def sample (c : Contract) :=
  match Capital.extract (forms1 ()) c with
  | .error _ => none
  | .ok r =>
    let q := Linked.question (forms1 ()) c
    some (minimum q,maximum q,r.result.confirmed,r.result.undecided)

theorem alone : sample reminder = some (0,0,0,0) := by
  simp only [sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem together : sample mixed = some (100,100,100,0) := by
  simp only [sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem previous : snapshot mixed = some (200,200,⟨100,0⟩) := by
  simp only [snapshot,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

end Example.LinkedCases

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
