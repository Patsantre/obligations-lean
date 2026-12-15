import Audit.BookSparseBankCheckExact
import Audit.BookBankGapTests
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace BankRevision
open BookBankGap
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
variable (c : BookBankGap.Case) (d : Int)
open Revision Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
    (rule : PolicyByFacts) (base : Question → Reply) (required : Question → Prop)

variable (freezeLoss freezeFee : Bool) (x : Shares) (v : Nat × Nat)

theorem check_registry (h : Atlas.serves P B k rule base)
    (prior : priorData c freezeLoss freezeFee x v (lock (protectedBy P rule) required) base) :
    accepts c d freezeLoss freezeFee x v = true ↔ improved required base (plans c d) P B k rule := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  rw [combined _ _ _ _ _ _ _ _ h,accepts_exact _ _ _ _ _ _ _ _ ok prior]

theorem free_test :
    accepts c d false false x v = BookBankGap.passes c d := by
  simp [accepts,branch,BookBankGap.passes]

example : accepts fixedShares (-9) true true ⟨2,1,0⟩ (4,3) = false ∧
    accepts fixedShares (-9) true false ⟨2,1,0⟩ (4,3) = true ∧
    accepts fixedShares (-1) true true ⟨2,1,0⟩ (4,3) = true ∧
    accepts fixedShares (-2) false false ⟨2,1,0⟩ (4,3) = false := by decide
end BankRevision
end Obligations.Audit.BookFill.Sparse
