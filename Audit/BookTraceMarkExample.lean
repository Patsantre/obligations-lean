import Audit.BookTraceMarkCheck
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


namespace Compare
open Surety.Deadline
def form (_ : Unit) := Examples.paperwork (15,false)
def origin (_ : Bool) := ()
def row (x : Nat) : Mark := ⟨⟨6,0⟩,.court,⟨x,x+200⟩⟩
def plan (b : Bool) : Marking := ⟨1,⟨.fixed,10⟩,[row 0,row (if b then 200 else 0)]⟩
def questions := requestList form origin (fun j => brief (form ()) (plan j))
def rangeAt (j : Bool) := assessed (form ()) (plan j) (questions j)

theorem erased : brief (form ()) (plan false) = brief (form ()) (plan true) := by rfl

theorem same : questions false = questions true := by
  rfl

theorem distinct : parts (plan false) ≠ parts (plan true) := by
  intro eq
  have wrong : samePartsList ((plan false).rows.map Mark.part) ((plan true).rows.map Mark.part) = true :=
    (samePartsList_exact ..).mpr eq
  contradiction

theorem concrete : questions false = ⟨⟨500,200,400,0⟩,⟨7,0⟩,⟨8,0⟩,()⟩ := by
  unfold questions requestList extractRequest
  unfold form
  rw [(Desk.read_exact _ _).mpr (Examples.originals (15,false))]
  simp only [decode_strip]
  rfl

theorem once : rangeAt false = ⟨200,0⟩ := by
  unfold rangeAt assessed
  rw [concrete]
  rfl

theorem twice : rangeAt true = ⟨400,0⟩ := by
  unfold rangeAt assessed
  rw [← same,concrete]
  rfl

end Compare
end OriginTrace
end Obligations.Audit.BookFill.Intake
