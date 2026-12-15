import Audit.BookDeriveExit
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open PaymentConsistency PaymentDischargeConsistency

def distribution : Recipe ⟨.performance,14⟩ := by
  intro _ a
  let h := a.history
  refine ⟨(h.order.allocate h.balances h.paid).toOption.map Subtype.val,fun valid => ?_⟩
  obtain ⟨v,computed⟩ := allocate_exists h valid.2
  obtain ⟨y,w⟩ := distribution_realizable a valid
  have eq := h.order.shares_unique _ _ _ _ v.property w.1
  refine ⟨y,?_,w⟩
  rw [computed]
  exact congrArg some eq

def settlement : Recipe ⟨.termination,1⟩ := by
  intro _ a
  let h := a.history
  refine ⟨(h.order.credit h.balances h.paid).toOption.map (executed h),fun valid => ?_⟩
  obtain ⟨v,computed,_⟩ := credit_exists h.order h.balances h.paid valid.2
  obtain ⟨y,w⟩ := settlement_realizable a valid
  refine ⟨y,?_,w⟩
  rw [computed]
  exact congrArg some (funext fun k => (w.2 .execution k _ ⟨v,computed,rfl⟩).symm)

end Obligations.Audit.BookDerive
