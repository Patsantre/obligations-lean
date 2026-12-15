import Audit.BookSparseReopenCheck
import Audit.BookSparseBankRaw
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

open Origin BookSuretyPayment
local notation "Docs" => fun w : OriginTrace.Domain P B sarbash k => Prod.fst (Subtype.val w)

def maintains (g : Question → Reply) :=
  reads P B rule Docs g ∧
  ∀ {I T : Type} (src : I → Origin.Source P sarbash) (ds : I → Int) (tags : I → Field → T),
    (∀ i, reflects (src i) (byFacts rule)) →
    ((∃ o, runs (archive P src ds tags) g o) ↔ matching P rule src ds tags)

variable (prev : Selection) (g : Question → Reply)
theorem retained_bank (h : Atlas.serves P B k rule g)
    (choose : ∀ {I : Type} (src : I → Origin.Source P sarbash),
      (∀ i, reflects (src i) (byFacts rule)) → records P rule src (changeLaw prev base))
    (keep : ∀ q, flexibleLocks P rule q → saved (changeLaw prev base) g q) :
    maintains P B k rule g := by
  have law : sound g := by obtain ⟨_,_,a,_⟩ := h; exact a
  have pinned {J : Type} (ss : J → Origin.Source P sarbash)
      (v : ∀ i, reflects (ss i) (byFacts rule)) : records P rule ss g := by
    intro i
    exact (keep _ ⟨protected_loss P rule _ (v i),distinct_suit .distribution⟩).trans (choose ss v i)
  exact ⟨initial P B rule g Docs _ h (fun ss v => automatic P rule _ ss v law (pinned ss v)),
    fun ss ds tags v => family _ _ _ _ _ _ v law (pinned ss v)⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
