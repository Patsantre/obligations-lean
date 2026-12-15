import Audit.BookTraceLoanEntryCheck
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
open Normal
set_option maxHeartbeats 3500000

def copy : Contract :=
  let c := dueClaim day10
  {c with actions := c.actions ++ c.actions}

theorem deduplicated : clean copy = dueClaim day10 := by rfl

def snapshot (c : Contract) :=
  match Capital.extract (forms1 ()) c with
  | .error _ => none
  | .ok r =>
    let u := request forms1 .byTermAndPayment r
    some (minimum u,maximum u,r.result)

theorem one_filing : snapshot (dueClaim day10) = some (200,200,⟨200,0⟩) := by
  simp only [snapshot,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem repeated_filing : snapshot copy = some (200,400,⟨200,0⟩) := by
  simp only [snapshot,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem cleaned_filing : snapshot (clean copy) = some (200,200,⟨200,0⟩) := by
  rw [deduplicated,one_filing]

theorem solved (mode : Mode) : consistent forms1 (fun _ => false) (fun _ : Unit => ())
    (fun _ => copy) mode .byTermAndPayment (fun _ => True) := by
  rw [consistent_exact]
  have e : (clean ∘ (fun _ : Unit => copy)) = fun _ => dueClaim day10 :=
    funext fun _ => deduplicated
  rw [e]
  apply (one forms1 (dueClaim day10) .byTermAndPayment mode accepted).mpr
  simp only [overlap,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

end Example
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
