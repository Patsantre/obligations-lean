import Audit.BookSparsePriorAtlas
import Audit.BookSparseBankTransfer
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
open Origin Sales.Timed BookSuretyPayment
variable (s : Origin.Source P sarbash)
local notation "C" => Origin.bankData s.bank
local notation "R" => byFacts (P := P) rule
local notation "N" => Versions.share s R

variable {T : Type} (src : I → Origin.Source P sarbash)
    (ds : I → Int) (tags : I → Field → T)

open Payments.Prior
local notation "Docs" => fun w : OriginTrace.Domain P B sarbash k => Prod.fst (Subtype.val w)
variable {J U : Type} (es : J → Payments.Episode U) (hold : Request → Bool) (prev : Selection)

def combinedRun :=
  ∃ g sheet out, Atlas.serves P B k rule g ∧ reads P B rule Docs g ∧
    runs (Payments.plans es) g sheet ∧ runs (archive P src ds tags) g out ∧
    ∀ q, untouched es hold q → g q = changeLaw prev base q

theorem combined_exact (all : ∀ p, Atlas.serves P B k rule (changeLaw p base))
    (ans : ∀ p, ∀ {I : Type} (ss : I → Origin.Source P sarbash),
      (∀ i, reflects (ss i) R) → records P rule ss (changeLaw p base))
    (valid : ∀ i, reflects (src i) R) :
    combinedRun P B k rule base src ds tags es hold prev ↔
      Payments.Prior.feasible es hold prev ∧ matching P rule src ds tags := by
  have safe (p) : sound (changeLaw p base) := by
    obtain ⟨_,_,a,_⟩ := all p
    exact a
  constructor
  · rintro ⟨g,o,out,cert,_,pay,bank,keep⟩
    have soundG : sound g := by obtain ⟨_,_,a,_⟩ := cert; exact a
    have same : records P rule src g := by
      intro i
      have off : untouched es hold (lossQ (bankData (src i).bank)) :=
        fun e => (distinct_suit .distribution e).elim
      exact (keep _ off).trans (ans prev src valid i)
    exact ⟨(fixed_rule es hold prev P B k rule base all).mp ⟨g,o,cert,pay,keep⟩,
      (family _ _ _ _ _ _ valid soundG same).mp ⟨out,bank⟩⟩
  rintro ⟨pay,bank⟩
  obtain ⟨sel,o,run,keep⟩ := restore es hold prev base safe pay
  obtain ⟨out,done⟩ := (family _ _ _ _ _ _ valid (safe sel) (ans sel src valid)).mpr bank
  have read := initial P B rule _ Docs _ (all sel)
    (fun ss v => automatic P rule _ ss v (safe sel) (ans sel ss v))
  exact ⟨_,o,out,all sel,read,run,done,keep⟩

end BankRevision
end Obligations.Audit.BookFill.Sparse
