import Audit.BookTraceLoanEntrySet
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

namespace Normal
variable (c : Contract) (out : PostedPayments String Party) (cut : Moment) (day : Nat)
  (d : Surety.DemandFacts)

def clean := {c with actions := arrange c.actions}

theorem valid : (clean c).validParts = c.validParts := by
  apply Bool.eq_iff_iff.mpr
  rw [parts_exact,parts_exact]
  simp only [clean,(spec c.actions).2]

theorem invariant (l : Loan String Party) :
    (prepare out (clean c) cut l).claims day d = (prepare out c cut l).claims day d := by
  apply BookBands.claims_same (prepare out (clean c) cut l) (c.actions.map (precise out)) day
  intro f
  change f ∈ (arrange c.actions).map (precise out) ↔ _
  simp only [List.mem_map,(spec c.actions).2]

def facts (r : Report Party) := (r.evidence,r.result)

theorem report :
    (computeReport out (clean c) cut day d).map facts =
      (computeReport out c cut day d).map facts := by
  unfold computeReport
  rw [valid]
  have changeLoan : loadLoan out (clean c) = loadLoan out c := rfl
  rw [changeLoan]
  cases c.validParts <;> simp [bind,Except.bind,throw,pure,Except.pure,Except.mapError,Except.map]
  cases loadLoan out c with
  | error err => rfl
  | ok l =>
    simp only [invariant]
    cases (prepare out c cut l).claims day d with
    | error err => rfl
    | ok o =>
      simp only
      cases readOutcome o <;> rfl

theorem original_facts (f : Desk.Form Party Bank) :
    (extract f (clean c)).map facts = (extract f c).map facts := by
  unfold extract
  cases Desk.readForm f with
  | none => rfl
  | some docs =>
    simp only
    cases decode docs with
    | none => rfl
    | some p =>
      simp only
      cases processing p with
      | none => rfl
      | some v => exact report c _ _ _ _

end Normal
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
