import Audit.BookSparseTwoRows
import Audit.BookSparseBankReason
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

open Revision

theorem certificate (base g : Question → Reply) (h : prior base) :
    explanation (rows fixedShares (-9)) base g charge [false,true] [] := by
  refine ⟨⟨true,by simp,rfl⟩,by decide,by simp,?_,?_,?_⟩
  · rintro ⟨f,o,safe,keep,all⟩
    have old : unified (rows fixedShares (-9)) holdCharge base :=
      ⟨f,o,safe,fun b e => keep b (.inl e),fun i _ => all i (by cases i <;> simp)⟩
    exact (by decide : (-9 : Int) ≠ -1) ((locked _ _ h).mp old)
  · intro js lt bad
    exact bad (tiny _ _ _ h.1 (fun _ => 0) js lt)
  intro ps lt
  exact False.elim (Nat.not_lt_zero _ lt)

theorem example_switch :
    ∃ base g o, prior base ∧ sound g ∧ (∀ i, agrees (rows fixedShares (-9) i) g o) ∧
      minimalChange (rows fixedShares (-9)) base g ∧ (∀ q, g q ≠ base q ↔ q = charge) ∧
      g charge = put charge (12,11) ∧
      explanation (rows fixedShares (-9)) base g charge [false,true] [] ∧
      ¬unified (rows fixedShares (-2)) (fun _ => False) base := by
  obtain ⟨base,h⟩ := prior_exists
  obtain ⟨g,o,safe,all,best,change,answer⟩ := switch base h
  exact ⟨base,g,o,h,safe,all,best,change,answer,certificate _ _ h,
    mt (free _ _ h).mp (by decide)⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
