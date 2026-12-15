import Audit.BookSparseBankCombined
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

open Origin Payments.Prior
theorem combined_registry :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I T J U : Type} (src : I → Origin.Source P sarbash)
        (es : J → Payments.Episode U) hold prev, (∀ i, reflects (src i) (byFacts rule)) →
        (∀ (ds : I → Int) (tags : I → Field → T),
          combinedRun P B k rule base src ds tags es hold prev ↔
          Payments.Prior.feasible es hold prev ∧ matching P rule src ds tags) ∧
        (combinedRun P B k rule base src (recorded P rule src) (key P ∘ src) es hold prev ↔
          Payments.Prior.feasible es hold prev) := by
  obtain ⟨law,covers,each,_⟩ := Atlas.universal P
  obtain ⟨policy,all⟩ := each B k
  let f := applyContext law policy
  have ans (p) {I : Type} (ss : I → Origin.Source P sarbash)
      (v : ∀ i, reflects (ss i) (byFacts policy)) : records P policy ss (changeLaw p f) :=
    fun i => original_loss P policy _ (v i) f (covers.1.2 policy) p
  refine ⟨policy,f,all,?_⟩
  intro I T J U src es hold prev valid
  refine ⟨fun ds tags => combined_exact _ _ _ _ _ _ _ _ _ _ _ all ans valid,?_⟩
  rw [combined_exact _ _ _ _ _ _ _ _ _ _ _ all ans valid,natural]
  exact ⟨And.left,fun h => ⟨h,supplied P policy src valid⟩⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
