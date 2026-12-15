import Audit.BookTraceLoanReplayExample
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

namespace Example
set_option maxHeartbeats 4500000

def reminder : Contract :=
  {dueClaim day6 with actions := [⟨1,⟨⟨6,0⟩,.mandatoryPretrialClaim,⟨1400,1600⟩⟩⟩]}

theorem reminder_gap : snapshot reminder = some (200,200,⟨0,0⟩) := by
  simp only [snapshot,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem no_overlap : Replay.fits .byTermAndPayment (forms1 ()) reminder = false := by
  simp only [Replay.fits,Replay.question,Capital.extract,requestList,extractRequest,read1,decode_strip]
  rfl

theorem no_key {K : Type _} (k : Unit → K) (rs : Unit → Report String)
    (ok : ∀ i, extract (forms1 i) reminder = .ok (rs i)) :
    ¬detailed forms1 (fun _ => false) id (fun i => suits .byTermAndPayment (rs i)) k
      (fun i => (rs i).result) (fun _ => True) :=
  Replay.obstruction forms1 (fun _ => false) id (fun _ => reminder) .byTermAndPayment ()
    no_overlap k _ rs ok

end Example

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
