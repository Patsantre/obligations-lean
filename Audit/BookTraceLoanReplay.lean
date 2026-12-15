import Audit.BookTraceLoanActivityGap
import Audit.BookBandsSample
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
namespace Replay
open BookBands
variable (out : PostedPayments String Party) (c : Contract) (cut : Moment) (day : Nat)
  (d : Surety.DemandFacts)

structure Record (P : Type) where
  loan : Loan String P
  date : Nat
  demand : Surety.DemandFacts

def record (l : Loan String Party) : Record Party :=
  ⟨restrictLoan day (prepare out (Normal.clean c) cut l),day,d⟩

def evaluate (x : Record Party) : Except Error Protected := do
  let o ← (x.loan.claims x.date x.demand).mapError Error.assessment
  readOutcome o

def fromLoan : Option (Record Party) :=
  (loadLoan out c).toOption.map (record out c cut day d)

def capture (f : Desk.Form Party Bank) : Option (Record Party) :=
  match Desk.readForm f with
  | none => none
  | some docs =>
    match decode docs with
    | none => none
    | some p =>
      match processing p with
      | none => none
      | some v => fromLoan (receive v.out p.onDay v.split) c p.cut p.day p.p.demand

def replay : Option (Record Party) → Except Error Protected
  | none => .error .documents
  | some x => evaluate x

theorem computed (r : Report Party) (ok : computeReport out c cut day d = .ok r) :
    replay (fromLoan out c cut day d) = .ok r.result := by
  obtain ⟨_,l,o,read,claims,res,_⟩ := (report_exact ..).mp ok
  have eq := restrict_exact day (prepare out (Normal.clean c) cut l) d none none
  rw [Normal.invariant,claims] at eq
  simp only [fromLoan,read,Except.toOption,Option.map,replay,evaluate,record,eq,
    Except.mapError,bind,Except.bind,res]

theorem captured (f : Desk.Form Party Bank) (r : Report Party) (ok : extract f c = .ok r) :
    replay (capture c f) = .ok r.result := by
  unfold extract at ok
  unfold capture
  cases h : Desk.readForm f with
  | none => rw [h] at ok; contradiction
  | some docs =>
    rw [h] at ok
    cases e : decode docs with
    | none => simp [e] at ok
    | some p =>
      simp only [e] at ok
      cases g : processing p with
      | none => simp [g] at ok
      | some v =>
        simp only [g] at ok
        simp only [e,g]
        exact computed _ _ _ _ _ _ ok

end Replay

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
