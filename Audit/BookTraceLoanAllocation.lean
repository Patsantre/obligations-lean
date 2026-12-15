import Audit.BookTraceLoanCatalogue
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

namespace Example.Two
open Normal
set_option maxHeartbeats 4500000
def doublePacket : Packet String Nat :=
  let z := sampleP
  let a := z.p.opening
  let loan := {a.loan with principal := 2100, schedule := [⟨1,1500⟩,⟨1,600⟩], accountsForPrincipal := by decide}
  {z with p := {z.p with opening := {a with loan := loan}}}

def twoForms (_ : Unit) := Desk.input (strip doublePacket) 0
def both : Contract :=
  ⟨day1,day1,.fixed day10,[⟨1,1500,.fixed day1⟩,⟨2,600,.fixed day1⟩],
    fun i => match i with
      | 0 => [(1,300)]
      | 1 => [(1,100)]
      | _ => [(1,900),(2,100)],
    [⟨1,⟨⟨6,0⟩,.court,⟨1300,1450⟩⟩⟩,⟨1,⟨⟨6,0⟩,.court,⟨1350,1500⟩⟩⟩,
     ⟨2,⟨⟨6,0⟩,.court,⟨100,350⟩⟩⟩,⟨2,⟨⟨7,0⟩,.court,⟨300,600⟩⟩⟩]⟩

def alternate := {both with allocation := fun i =>
  match i with
  | 0 => [(1,300)]
  | 1 => [(1,100)]
  | _ => [(1,1000)]}


def left := clean {both with actions := (both.actions.drop 1).take 2}
def right := clean {alternate with actions := alternate.actions.take 3}

def result (c : Contract) :=
  match Capital.extract (twoForms ()) c with
  | .error _ => none
  | .ok r =>
    let u := request twoForms .byTermAndPayment r
    some (minimum u,maximum u,r.result)

theorem read2 : Desk.readForm (twoForms ()) = some (strip doublePacket) :=
  (Desk.read_exact _ _).mpr ⟨rfl,rfl,(Examples.checked_pair 15 17 17 false).till⟩

theorem first : result left = some (250,400,⟨400,0⟩) := by
  simp only [result,Capital.extract,request,requestList,extractRequest,read2,decode_strip]
  rfl
theorem second : result right = some (250,400,⟨350,0⟩) := by
  simp only [result,Capital.extract,request,requestList,extractRequest,read2,decode_strip]
  rfl

def compare (m : Mode) :=
  let make := makeRow id (fun a => Capital.extract (twoForms ()) a)
    (fun _ r => request twoForms .byTermAndPayment r)
  compareRows m (make left) (make right)

theorem distinction : compare .short = false ∧ compare .dated = true ∧ compare .full = true :=
  by
    simp only [compare,makeRow,Capital.extract,request,requestList,extractRequest,read2,decode_strip]
    exact ⟨rfl,rfl,rfl⟩
end Example.Two

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
