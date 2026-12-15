import Audit.BookTraceLoanTimingPair
import Audit.BookTraceLoanCapacity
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

namespace Example.Shifted
set_option maxHeartbeats 4500000
open Two
def shifted : Packet String Nat :=
  let z := doublePacket
  let a := z.p.opening
  let loan := {a.loan with principal := 2500, schedule := [⟨1,2100⟩,⟨6,400⟩], accountsForPrincipal := by decide}
  {z with p := {z.p with opening := {a with loan := loan, terms := {a.terms with totalPaymentLimit := some 2000}}}}
def docs (_ : Unit) := Desk.input (strip shifted) 0
def splitDue : Contract :=
  {both with schedule := [⟨1,2100,.fixed day1⟩,⟨2,400,.fixed day6⟩], actions := [⟨1,⟨⟨6,0⟩,.court,⟨1300,2100⟩⟩⟩]}
def inspect (c : Contract) :=
  match Capital.extract (docs ()) c with
  | .error _ => none
  | .ok r =>
    let q := Linked.question (docs ()) c
    some (minimum q,maximum q,r.result.confirmed,r.result.undecided)

def oldest := {splitDue with allocation := alternate.allocation}

theorem readShifted : Desk.readForm (docs ()) = some (strip shifted) :=
  (Desk.read_exact _ _).mpr ⟨rfl,rfl,(Examples.checked_pair 15 17 17 false).till⟩

theorem kept : Timing.project .afterLast splitDue = splitDue ∧
    Timing.project .afterLast oldest = oldest := ⟨rfl,rfl⟩

theorem assigned : inspect splitDue = some (700,700,800,0) := by
  simp only [inspect,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,readShifted,decode_strip]
  rfl

theorem first_due : inspect oldest = some (700,700,700,0) := by
  simp only [inspect,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,readShifted,decode_strip]
  rfl

theorem mismatch (c : Contract) (a b n g : Nat)
    (h : inspect c = some (a,b,n,g)) (bad : b < n) :
    ¬Linked.common docs (fun _ => false) id (fun _ => c) (fun _ => True) := by
  intro ok
  have fit := ((Linked.common_exact ..).mp ok).2.2 ()
  obtain ⟨r,e,l⟩ := (Linked.fits_exact ..).mp fit
  unfold inspect at h
  change Capital.extract (docs ()) c = .ok r at e
  rw [e] at h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,bound,firm,_⟩ := h
  have le := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans l (Nat.min_le_left _ _))
  exact Nat.not_le_of_lt bad (firm ▸ bound ▸ le)

theorem conflict :
    ¬Timing.common docs (fun _ => false) id (fun _ => splitDue) .afterLast (fun _ => True) := by
  intro h
  exact mismatch splitDue 700 700 800 0 assigned (by decide) h.2
end Example.Shifted

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
