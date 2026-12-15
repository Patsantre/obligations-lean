import Audit.BookSparsePriorRaw
import Audit.BookSparseBankResult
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

open Payments Payments.Prior

def rawRun {J U Id Party : Type} [DecidableEq Id] [DecidableEq Party]
    (src : I → Origin.Source P sarbash) (xs : J → Raw Id Party U) (hold : Request → Bool) (prev : Selection) :=
  ∃ es, backed xs es ∧ combinedRun P B k rule base src (recorded P rule src)
    (key P ∘ src) es hold prev

theorem raw_registry :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I J U Id Party : Type} [DecidableEq J] [DecidableEq U] [DecidableEq Id] [DecidableEq Party]
        (src : I → Origin.Source P sarbash) (xs : J → Raw Id Party U)
        (ids : List J) (cover : ∀ i, i ∈ ids) hold prev,
        (∀ i, reflects (src i) (byFacts rule)) →
        (Payments.Prior.review xs ids hold prev cover = some .accepted ↔ rawRun P B k rule base src xs hold prev) := by
  obtain ⟨policy,f,h,all⟩ := combined_registry P B k
  refine ⟨policy,f,h,?_⟩
  intro I J U Id Party _ _ _ _ src xs ids cover hold prev valid
  have eq (es : J → Episode U) (ok : backed xs es) :
      Payments.Prior.review xs ids hold prev cover = some .accepted ↔
      combinedRun P B k policy f src (recorded P policy src) (key P ∘ src) es hold prev := by
    rw [evaluated xs ids hold prev cover es ok,Option.some.injEq,
      (diagnose_exact es hold prev ids cover).2.2,(all (T := Unit) src es hold prev valid).2]
  constructor
  · intro yes
    have haveData : ∃ es, backed xs es := by
      apply Classical.byContradiction
      intro bad
      rw [(no_data xs ids hold prev cover).mpr bad] at yes
      contradiction
    obtain ⟨es,ok⟩ := haveData
    exact ⟨es,ok,(eq es ok).mp yes⟩
  rintro ⟨es,ok,run⟩
  exact (eq es ok).mpr run
end BankRevision
end Obligations.Audit.BookFill.Sparse
