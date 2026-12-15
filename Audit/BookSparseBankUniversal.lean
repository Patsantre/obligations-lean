import Audit.BookSparseBankRevised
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

variable {T : Type} (prev : Selection) (ps : I → Fragment K V T sarbash)
local notation "Old" => changeLaw prev base

def resolved :=
  ∃ g o, Atlas.serves P B k rule g ∧ maintains P B k rule g ∧ runs ps g o ∧
    (∀ q, flexibleLocks P rule q → saved Old g q) ∧
    (∀ q, required q → saved Old g q) ∧ minimalChange (entries ps) Old g ∧
    ∀ q, g q ≠ Old q →
      (∃ ids qs, explanation (entries ps) Old g q ids qs) ∧
      ∃ i j, ((entries ps i).ask = q ∨ (entries ps j).ask = q) ∧ clash (entries ps) Old g q i j

theorem universal_revision :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I K T : Type} {V : K → Type} (ps : I → Fragment K V T sarbash) required prev,
      resolved P B k rule base required prev ps ↔
        ∀ ids : List (Index ps), solves (entries ps)
          (lock (flexibleLocks P rule) (fun q => q ∈ relevant (entries ps) required ids))
          (changeLaw prev base) (fun i => i ∈ ids) := by
  obtain ⟨law,covers,each,_⟩ := Atlas.universal P
  obtain ⟨policy,all⟩ := each B k
  let f := applyContext law policy
  refine ⟨policy,f,all,?_⟩
  intro I K T V plans req p
  have ok : sound (changeLaw p f) := by obtain ⟨_,_,a,_⟩ := all p; exact a
  rw [← finite_locks _ _ _ ok req,← reopen _ _ _ _ _ _ _ _ all]
  constructor
  · rintro ⟨g,o,h,_,run,rest⟩
    exact ⟨g,o,h,run,rest⟩
  rintro ⟨g,o,h,run,keep,rest⟩
  refine ⟨g,o,h,retained_bank P B k policy f p g h ?_ keep,run,keep,rest⟩
  intro J src valid i
  exact original_loss P policy _ (valid i) f (covers.1.2 policy) p
end BankRevision
end Obligations.Audit.BookFill.Sparse
