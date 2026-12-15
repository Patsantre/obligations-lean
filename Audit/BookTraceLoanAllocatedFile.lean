import Audit.BookTraceLoanAllocatedLaw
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

namespace Allocated
variable (f : Desk.Form Party Bank) (c : Contract) (r : Timing.Reading)

def make (x : Replay.Record Party) (original : Request) : Option Request :=
  match x.loan.endEvent with
  | .debtorLiquidated m =>
    if m.day ≤ x.date then some (request x.loan x.date m x.loan.tranches original.history.collectible)
    else none
  | _ => none

def ask : Option Request := do
  let x ← Replay.capture c f
  let orig ← extractRequest f []
  make x orig

theorem make_valid (x : Replay.Record Party) (orig q : Request) (h : make x orig = some q) :
    SuretyConsistency.filingModel.admissible q := by
  unfold make at h
  split at h
  · split at h
    · rename_i active
      cases Option.some.inj h
      exact admissible _ _ _ _ _ active
    contradiction
  contradiction

theorem ask_valid (q : Request) (h : ask f c = some q) :
    SuretyConsistency.filingModel.admissible q := by
  unfold ask at h
  cases a : Replay.capture c f with
  | none => simp [a,bind,Option.bind] at h
  | some x =>
    cases b : extractRequest f [] with
    | none => simp [a,b,bind,Option.bind] at h
    | some orig =>
      simp only [a,b,bind,Option.bind] at h
      exact make_valid x orig q h

structure Row where
  query : Request
  result : Protected

def read : Option Row :=
  if Timing.supported f c then
    match extract f (Timing.project r c), ask f (Timing.project r c) with
    | .ok o,some q => some ⟨q,o.result⟩
    | _,_ => none
  else none

def sourced (x : Row) :=
  Timing.supported f c = true ∧
  (∃ o, extract f (Timing.project r c) = .ok o ∧ o.result = x.result) ∧
  ask f (Timing.project r c) = some x.query

theorem read_exact (x : Row) : read f c r = some x ↔ sourced f c r x := by
  cases x
  cases h : Timing.supported f c <;> cases a : extract f (Timing.project r c) <;>
    cases b : ask f (Timing.project r c) <;>
    simp [read,sourced,h,a,b] <;> exact and_comm

theorem fixed (x : Row) (h : sourced f c r x) :
    Replay.replay (Replay.capture (Timing.project r c) f) = .ok x.result := by
  obtain ⟨o,ok,eq⟩ := h.2.1
  rw [← eq]
  exact Replay.captured _ _ _ ok

def fits (x : Row) := floorAt x.query x.result ≤ ceilingAt x.query x.result
def testOne :=
  match read f c r with
  | none => false
  | some x => decide (floorAt x.query x.result ≤ ceilingAt x.query x.result)

theorem one_exact : testOne f c r = true ↔ ∃ x, sourced f c r x ∧ fits x := by
  simp only [← read_exact]
  cases h : read f c r <;> simp [testOne,h,fits]

end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
