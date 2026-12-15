import Audit.BookIntakeFiling
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open IndependentGuarantee BookBank
open IndependentGuarantee.GuaranteeResponse IndependentGuarantee.GuarantorLiability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (v : Award String Party)

open IndependentGuaranteeConsistency
@[noinline, nospecialize] def assignmentTest (h : Assignment.File Id Party) (t : Moment) :=
  decide (h.deal.instrument = h.terms.id ∧ h.deal.fromParty = h.holder ∧
    h.deal.fromParty ≠ h.deal.toParty ∧ h.deal.toParty ≠ h.terms.guarantor ∧
    h.deal.toParty ≠ h.terms.principal) && anySuccess (h.main.atTime h.terms t)

theorem assignment_exact (a : Assessment (Assignment.File Id Party) AssignmentClause) :
    assignmentTest a.history a.cut = true ↔ Assignment.model.admissible a := by
  simp only [assignmentTest,Bool.and_eq_true,decide_eq_true_iff,any_exact]
  rfl

@[noinline, nospecialize] def stateRead (f : Variation.File Id Party) (t : Moment) :=
  f.stateAt t

def dispatchTest :=
  decide ((dispatched l).toOption = some (some (issue l)) ∧
    (stateRead (BookBank.file l true) (cut l)).toOption = some (stateCase l).history) &&
  assignmentTest (assignmentCase l candidate).history (assignmentCase l candidate).cut &&
  filingTest (packetCase l).history (packetCase l).cut

theorem dispatch_exact : dispatchTest l candidate = true ↔ BookBank.evidence l candidate := by
  simp only [dispatchTest,stateRead,BookBank.evidence,Bool.and_eq_true,decide_eq_true_iff,ok_option,
    assignment_exact (assignmentCase l candidate),filing_exact (packetCase l),and_assoc]

end Obligations.Audit.BookFill.Intake
