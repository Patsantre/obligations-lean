import Audit.BookTraceLoanAllocation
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

namespace Example.Activity
set_option maxHeartbeats 4500000
def packet (skip : Nat) : Packet String Nat :=
  let z := sampleP
  let a := z.p.opening
  let terms := {a.terms with activeOn := fun d => d != skip}
  {z with p := {z.p with opening := {a with terms := terms}}}

def form (skip : Nat) := Desk.input (strip (packet skip)) 0
def forms (i : Bool) := form (if i then 3 else 5)
def bundle : Contract :=
  {dueClaim day10 with actions := [⟨1,⟨⟨3,0⟩,.court,⟨1400,1500⟩⟩⟩,
    ⟨1,⟨⟨4,0⟩,.court,⟨1450,1550⟩⟩⟩,⟨1,⟨⟨5,0⟩,.court,⟨1550,1650⟩⟩⟩]}

def snapshot (n : Nat) :=
  match Capital.extract (form n) bundle with
  | .error _ => none
  | .ok r =>
    let u := request (fun _ => form n) .byTermAndPayment r
    some (minimum u,maximum u,r.result.confirmed,r.result.undecided)

theorem read (n : Nat) : Desk.readForm (form n) = some (strip (packet n)) :=
  (Desk.read_exact _ _).mpr ⟨rfl,rfl,(Examples.checked_pair 15 17 17 false).till⟩

theorem amounts : snapshot 3 = some (0,200,200,0) ∧ snapshot 5 = some (0,200,150,0) := by
  simp only [snapshot,Capital.extract,request,requestList,extractRequest,read,decode_strip]
  exact ⟨rfl,rfl⟩

def row (n : Nat) :=
  makeRow (fun _ => bundle) (fun d => Capital.extract (form d) bundle)
    (fun d r => request (fun _ => form d) .byTermAndPayment r) n

theorem conflict : compareRows .full (row 3) (row 5) = false := by
  simp only [row,makeRow,Capital.extract,request,requestList,extractRequest,read,decode_strip]
  rfl

end Example.Activity

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
