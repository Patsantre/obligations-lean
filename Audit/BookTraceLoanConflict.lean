import Audit.BookTraceLoanSingleton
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
set_option maxHeartbeats 3500000

theorem deadline_conflict : overlap forms1 (dueClaim day5) .original = false := by
  simp only [overlap,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem deadline_repaired : overlap forms1 (dueClaim day5) .byTerm = true := by
  simp only [overlap,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem prior_conflict : overlap forms1 priorClaim .byTerm = false := by
  simp only [overlap,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem prior_repaired : overlap forms1 priorClaim .byTermAndPayment = true := by
  simp only [overlap,Capital.extract,request,requestList,extractRequest,read1,decode_strip]
  rfl

theorem separation (mode : Mode) :
    ¬solution forms1 (dueClaim day5) .original mode ∧ solution forms1 (dueClaim day5) .byTerm mode ∧
    ¬solution forms1 priorClaim .byTerm mode ∧ solution forms1 priorClaim .byTermAndPayment mode := by
  refine ⟨?_,(one _ _ _ _ accepted).mpr deadline_repaired,?_,(one _ _ _ _ accepted).mpr prior_repaired⟩
  · intro h
    exact Bool.false_ne_true (deadline_conflict.symm.trans ((one _ _ _ _ accepted).mp h))
  intro h
  exact Bool.false_ne_true (prior_conflict.symm.trans ((one _ _ _ _ accepted).mp h))

end Example
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
