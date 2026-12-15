import Audit.BookTraceLoanActivity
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

def make (f : Nat → Desk.Form String Nat) (c : Contract) (i : Nat) :=
  makeRow (fun _ => c) (fun d => Capital.extract (f d) c)
    (fun d r => request (fun _ => f d) .byTermAndPayment r) i

theorem required (f : Nat → Desk.Form String Nat) (c : Contract) (C : (Bool → Cash → Nat) → Prop)
    (ok : joined (fun i : Bool => f (if i then 3 else 5)) (fun _ => false) id (fun _ => c)
      .full .byTermAndPayment C) :
    compareRows .full (make f c 3) (make f c 5) = true := by
  obtain ⟨_,_,rs,e,h⟩ := (joined_exact ..).mp ok
  have a : Capital.extract (f 3) c = .ok (rs true) := e true
  have b : Capital.extract (f 5) c = .ok (rs false) := e false
  simp only [make,makeRow,a,b,compare_exact]
  exact h true false

theorem impossible (C : (Bool → Cash → Nat) → Prop) :
    ¬joined forms (fun _ => false) id (fun _ => bundle) .full .byTermAndPayment C := by
  intro ok
  exact Bool.false_ne_true (conflict.symm.trans (required form bundle C ok))

end Example.Activity

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
