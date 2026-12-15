import Audit.BookIntakeBankEq
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open IndependentGuarantee BookBank
open IndependentGuarantee.GuaranteeResponse IndependentGuarantee.GuarantorLiability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (h : GuaranteePacketConsistency.PacketCase Id Party) (t : Moment)
@[noinline, nospecialize] def filingTest :=
  let f := h.file
  let c := f.caseData
  let g := h.terms
  let raw := h.raw
  decide (f.originalTerms.toOption = some g ∧
    (c.filing f.original.id h.demandId (some (.atMoment t))).toOption = some raw ∧
    (raw.inspect g.presentation (.atMoment t)).toOption = some (.assembled h.times) ∧
    raw.main.guarantee = g.id ∧ raw.subject = g.subject ∧ raw.main.toParty = g.guarantor ∧
    raw.main.fromParty = g.beneficiary ∧ raw.ground = g.callEvent ∧
    (c.filedAt raw g.presentation h.times (.atMoment t)).toOption = some (.atTime h.filed) ∧
    (c.windowAt g (.atMoment h.filed)).toOption = some (some h.window) ∧
    h.times.arrived = .atTime h.received ∧
    (raw.requestArrival (.atMoment t)).toOption = some (.atTime h.received) ∧ raw.additions.filter raw.related = [])

theorem filing_exact (a : Assessment (GuaranteePacketConsistency.PacketCase Id Party) Unit) :
    filingTest a.history a.cut = true ↔ GuaranteePacketConsistency.model.admissible a := by
  simp only [filingTest,decide_eq_true_iff,ok_option]
  rfl

end Obligations.Audit.BookFill.Intake
