import Audit.BookTraceLoanAtlasDecision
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

namespace Atlas
open Versions.Catalog Identity

inductive View where
  | original
  | detailed
  deriving DecidableEq

structure Input where
  contract : Contract
  reading : Option Timing.Reading
  view : View

def selectedContract (x : Input) :=
  match x.reading with
  | none => x.contract
  | some r => Timing.project r x.contract

def read (form : Desk.Form Party Bank) (x : Input) : Option Request :=
  if Due.ready form x.contract then
    let c := selectedContract x
    match x.view with
    | .original => extractRequest form (Linked.brief form c)
    | .detailed => Due.ask c form
  else none

theorem original_valid (form : Desk.Form Party Bank) (xs : Lawsuits String Party)
    (q : Request) (ok : extractRequest form xs = some q) :
    SuretyConsistency.filingModel.admissible q := by
  unfold extractRequest at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i p _
  cases e : processing p with
  | none => simp [e] at ok
  | some v =>
    simp only [e,Option.map,Option.some.injEq] at ok
    subst q
    exact (summary_ok ..).2

theorem read_valid (form : Desk.Form Party Bank) (x : Input)
    (q : Request) (ok : read form x = some q) : SuretyConsistency.filingModel.admissible q := by
  unfold read at ok
  split at ok
  · rename_i h
    have active : Due.ready form (selectedContract x) = true := by
      unfold selectedContract
      cases x.reading with
      | none => exact h
      | some r => exact Due.both _ _ h r
    obtain ⟨o,e⟩ := (Due.ready_exact ..).mp active
    cases t : x.view with
    | original =>
      simp only [t] at ok
      exact original_valid _ _ q ok
    | detailed =>
      simp only [t] at ok
      exact Due.admissible (x := ⟨q,o.result⟩) (f := form) (c := selectedContract x)
        ⟨⟨o,e,rfl⟩,ok⟩
  contradiction

theorem read_some (form : Desk.Form Party Bank) (x : Input) :
    (read form x).isSome = Due.ready form x.contract := by
  unfold read
  cases h : Due.ready form x.contract with
  | false => rfl
  | true =>
    have active : Due.ready form (selectedContract x) = true := by
      unfold selectedContract
      cases x.reading with
      | none => exact h
      | some r => exact Due.both _ _ h r
    obtain ⟨o,e⟩ := (Due.ready_exact ..).mp active
    cases x.view with
    | detailed =>
      obtain ⟨q,a,_⟩ := Due.from_report _ _ _ e
      simp [a]
    | original =>
      simp only [if_true,extractRequest]
      unfold extract at e
      split at e
      · contradiction
      split at e
      · contradiction
      split at e
      · contradiction
      simp_all
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
