import Audit.BookTraceSix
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


def extractRequest (form : Desk.Form Party Bank) (xs : Lawsuits String Party) : Option Request :=
  match Desk.readForm form with
  | none => none
  | some docs =>
    match decode docs with
    | none => none
    | some p => (processing p).map (fun v =>
        docket (receive v.out p.onDay v.split) p.cut p.day v.amount xs)

theorem extracted {form : Desk.Form Party Bank} (t : File form sarbash)
    {s : Origin.Source Party sarbash} (h : Preserved t.start s) (xs : Lawsuits String Party) :
    extractRequest form xs = some (requestAt s.book xs) := by
  have processed : processing t.packet = some t.data.result := (compute_exact ..).mpr t.data.input.1
  unfold extractRequest
  rw [(Desk.read_exact _ _).mpr t.original]
  simp only [decode_strip,processed,Option.map]
  unfold requestAt
  rw [h.posted,h.date,h.day,h.amount,t.matched.posted,t.matched.cut,t.matched.day,t.matched.amount]

variable {I : Type} {J : Type _} (fs : I → Desk.Form Party Bank)
  (atFile : J → I) (xs : J → Lawsuits String Party)

def requestList (j : J) :=
  (extractRequest (fs (atFile j)) (xs j)).getD ⟨⟨0,0,0,0⟩,⟨0,0⟩,⟨0,0⟩,()⟩

def hearings (src : I → Origin.Source Party sarbash) (j : J) : Version (Copy src) Party :=
  (unchanged src (atFile j),xs j)

theorem requests_exact (ts : ∀ i, File (fs i) sarbash)
    (src : I → Origin.Source Party sarbash) (h : ∀ i, Preserved (ts i).start (src i)) :
    requestsAt src (hearings atFile xs src) = requestList fs atFile xs := by
  funext j
  unfold requestList
  rw [extracted (ts (atFile j)) (h (atFile j))]
  rfl

end OriginTrace
end Obligations.Audit.BookFill.Intake
