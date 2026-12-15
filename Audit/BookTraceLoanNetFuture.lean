import Audit.BookTraceLoanNetVerify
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

namespace Example.Future
set_option maxHeartbeats 4500000
open Two
def shifted : Packet String Nat :=
  let z := doublePacket
  let a := z.p.opening
  let loan := {a.loan with principal := 2500, schedule := [⟨1,2100⟩,⟨10,400⟩], accountsForPrincipal := by decide}
  {z with p := {z.p with opening := {a with loan := loan, terms := {a.terms with totalPaymentLimit := some 2000}}}}
def docs (_ : Unit) := Desk.input (strip shifted) 0
def splitDue : Contract :=
  {both with schedule := [⟨1,2100,.fixed day1⟩,⟨2,400,.fixed day10⟩], actions := [⟨1,⟨⟨6,0⟩,.court,⟨1300,2100⟩⟩⟩]}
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

theorem base : reconstructed docs (fun _ => false) sarbash := by
  have passed : passes shifted = true := by decide
  have desc := (Desk.read_exact ..).mp readShifted
  obtain ⟨d⟩ := (data_exact shifted).mpr ⟨⟨desc.2.2⟩,passed⟩
  let t : File (docs ()) sarbash := ⟨_,desc,rfl,d⟩
  apply (from_documents ..).mpr
  intro i j
  cases i
  cases j
  rw [t.real,Desk.agrees_exact]
  exact ⟨fun _ _ _ a b => Option.some.inj (a.symm.trans b),
    fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩

theorem result_for (c : Contract) (a b n : Nat)
    (h : inspect c = some (a,b,n,0)) :
    ∃ o, Capital.extract (docs ()) c = .ok o ∧ o.result.confirmed = n ∧ o.result.undecided = 0 := by
  unfold inspect at h
  cases t : Capital.extract (docs ()) c with
  | error err => rw [t] at h; contradiction
  | ok o =>
    rw [t] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨o,rfl,h.2.2⟩

def bounds (c : Contract) := (Net.ask (docs ()) c).map fun x => (minimum x,maximum x)

theorem corrected : bounds splitDue = some (800,800) := by
  simp only [bounds,Net.ask,Replay.capture,extractRequest,readShifted,decode_strip]
  rfl

theorem unchanged : bounds oldest = some (700,700) := by
  simp only [bounds,Net.ask,Replay.capture,extractRequest,readShifted,decode_strip]
  rfl

theorem solved : Net.exactFamily docs (fun _ => false) (fun _ : Bool => ())
    (fun i => if i then splitDue else oldest) .afterLast (fun _ => True) := by
  refine (Net.family_exact ..).mpr ⟨base,trivial,?_⟩
  intro i
  cases i
  · exact Net.cert (docs ()) oldest 700 0 kept.2 rfl (result_for _ _ _ _ first_due) unchanged
  exact Net.cert (docs ()) splitDue 800 0 kept.1 rfl (result_for _ _ _ _ assigned) corrected

def varying (n : Nat) := {splitDue with allocation := (Shifted.varying n).allocation}
end Example.Future

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
