import Audit.BookIntakeDamageEq
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Desk
open PaymentAllocation DesignatedPayment BookRevaluation BookPayments
variable {Bank : Type} [DecidableEq Bank] (d : Till Party Bank)
local notation "G" => d.file
local notation "C" => d.cash
local notation "W" => d.file.wires
local notation "H" => d.file.horizon
local notation "R" => d.file.profile
local notation "X" => d.file.first
local notation "Q" => BookRevaluation.docket d.file d.days
set_option maxHeartbeats 600000

variable (h : CreditorFaultConsistency.History Id Party) (cut known : Moment)
def capTest (x : LiabilityCapConsistency.History Id Party) :=
  decide (x.file.limit = .full ∧ x.file.limitTerms = some ⟨x.file.ref,some x.statute,some x.clause⟩ ∧
    x.statute.ceiling = some x.ceiling ∧
    cut.before x.clause.agreed = false ∧ x.clause.agreed.before x.file.ref.occurred = true ∧
    x.clause.adhesion.atTime known = some x.adhesion ∧ x.clause.consumerCreditor.atTime known = some x.consumer ∧
    x.clause.intentRecordClosed = none ∧ x.clause.intentionalBreach.atTime known = some x.intent ∧
    x.clause.otherBar.atTime known = some false)

theorem cap_exact (q : BookSanctions.Case Id Party) (u : BookLoss.Limit Id) :
    capTest q.interest.cut q.interest.knownThrough (BookLoss.assessment q u).history = true ↔ BookLoss.ready q u := by
  simp only [capTest,decide_eq_true_iff]
  rfl

def conductTest :=
  let r := h.review
  let o := h.order
  decide (r.reasons = [h.basis.reason] ∧ r.target = .allDamages ∧
    h.basis.reason.established ((r.evidenceClosed.filter (fun t => !known.before t)).getD known) = some true ∧
    known.before cut = false ∧ r.throughTime.before r.ref.occurred = false ∧
    r.evidenceClosed.any (·.before r.throughTime) = false ∧ o.known.before r.throughTime = false ∧
    r.evidenceClosed.any (o.known.before ·) = false ∧ cut.before r.throughTime = false ∧
    known.before o.known = false ∧ r.order = some o ∧ o.base = h.net + h.prior ∧
    h.net + h.prior ≠ 0 ∧ o.remaining ≤ h.net ∧
    (h.basis.power = .mustReduce → o.remaining ≠ h.net + h.prior))

theorem conduct_exact :
    conductTest h cut known = true ↔ (CreditorFaultConsistency.model Id Party).admissible ⟨h,cut,known,()⟩ := by
  simp only [conductTest,decide_eq_true_iff]
  rfl

end Desk

end Obligations.Audit.BookFill.Intake
