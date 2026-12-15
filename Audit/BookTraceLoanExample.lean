import Audit.BookTraceLoanCheck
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
open Surety
set_option maxHeartbeats 3500000
def day1 : Date := ⟨1,1,1,by decide⟩
def sampleP : Packet String Nat :=
  let z := Examples.series (15,false)
  let a := z.p.opening
  let loan := {a.loan with openedOn := 1}
  {z with p := {z.p with opening := {a with loan := loan}}}
def forms1 (_ : Unit) := Desk.input (strip sampleP) 0

def day5 : Date := ⟨1,1,5,by decide⟩
def day6 : Date := ⟨1,1,6,by decide⟩
def day10 : Date := ⟨1,1,10,by decide⟩
def termsAt (lastDay : Date) (day a b : Nat) : Capital.Contract :=
  ⟨day1,day1,.fixed lastDay,[⟨1,2100,.fixed day1⟩],fun _ => [],[⟨1,⟨⟨day,0⟩,.court,⟨a,b⟩⟩⟩]⟩

theorem described : Desk.describes (forms1 ()) (strip sampleP) :=
  ⟨rfl,rfl,(Examples.checked_pair 15 17 17 false).till⟩

theorem read1 : Desk.readForm (forms1 ()) = some (strip sampleP) :=
  (Desk.read_exact _ _).mpr described

theorem accepted : reconstructed forms1 (fun _ => false) sarbash := by
  have passed : passes sampleP = true := by decide
  obtain ⟨d⟩ := (data_exact sampleP).mpr ⟨⟨described.2.2⟩,passed⟩
  let t : File (forms1 ()) sarbash := ⟨_,described,rfl,d⟩
  apply (from_documents ..).mpr
  intro i j
  cases i
  cases j
  rw [t.real,Desk.agrees_exact]
  exact ⟨fun _ _ _ a b => Option.some.inj (a.symm.trans b),
    fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩

def dueClaim (lastDay : Date) := termsAt lastDay 6 1400 1600
def priorClaim := termsAt day10 6 1200 1400

def observation (c : Capital.Contract) :=
  match Capital.extract (forms1 ()) c with
  | .error _ => none
  | .ok r => some (r.result.confirmed,r.result.undecided,r.evidence.ledger.map Paid.amount,
      r.evidence.limits.map (fun x : Nat × Window => x.2.last))

theorem after_deadline : observation (dueClaim day5) = some (0,0,[300,100,1000],[5]) := by
  unfold observation Capital.extract
  rw [read1]
  simp only [decode_strip]
  rfl

theorem at_deadline : observation (dueClaim day6) = some (200,0,[300,100,1000],[6]) := by
  unfold observation Capital.extract
  rw [read1]
  simp only [decode_strip]
  rfl

theorem already_paid : observation priorClaim = some (0,0,[300,100,1000],[10]) := by
  unfold observation Capital.extract
  rw [read1]
  simp only [decode_strip]
  rfl

end Example
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
