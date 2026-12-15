import Audit.BookTraceLoanExample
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
variable (fs : Unit → Desk.Form String Nat) (c : Capital.Contract) (v : View)

def solution (mode : Mode) :=
  joined fs (fun _ => false) (fun _ : Unit => ()) (fun _ => c) mode v (fun _ => True)

def request (r : Report String) :=
  requestList fs (fun _ : Unit => ()) (fun _ => suits v r) ()

def overlap :=
  match Capital.extract (fs ()) c with
  | .error _ => false
  | .ok r =>
    let u := request fs v r
    decide (floorAt u r.result ≤ ceilingAt u r.result)

theorem one (mode : Mode) (base : reconstructed fs (fun _ => false) sarbash) : solution fs c v mode ↔ overlap fs c v = true := by
  rw [solution,joined_exact]
  constructor
  · rintro ⟨_,_,rs,e,h⟩
    have hit : Capital.extract (fs ()) c = .ok (rs ()) := e ()
    rw [overlap,hit]
    apply decide_eq_true
    have fit := h () () rfl rfl
    unfold request
    simp only [requestList] at fit ⊢
    exact fit
  intro h
  unfold overlap at h
  cases e : Capital.extract (fs ()) c with
  | error err => rw [e] at h; contradiction
  | ok r =>
    rw [e] at h
    refine ⟨base,trivial,fun _ => r,fun _ => rfl,?_⟩
    intro i j _ _
    cases i
    cases j
    exact of_decide_eq_true h

theorem raw_error (mode : Mode) :
    ¬joined Compare.form (fun _ => false) (fun _ : Unit => ()) (fun _ => dueClaim day5)
      mode v (fun _ => True) := by
  apply failed _ _ _ _ _ _ _ () (.assessment .dateMismatch)
  unfold Capital.extract Compare.form
  rw [(Desk.read_exact _ _).mpr (Examples.originals (15,false))]
  simp only [decode_strip]
  rfl

end Example
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
