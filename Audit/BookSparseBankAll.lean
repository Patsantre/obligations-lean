import Audit.BookSparseBankFamily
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

theorem all_atlas (valid : ∀ i, reflects (src i) R) (h : Atlas.serves P B k rule base)
    (a : records P rule src base) :
    improved required base (archive P src ds tags) P B k rule ↔ matching P rule src ds tags := by
  constructor
  · rintro ⟨g,o,⟨_,_,safe,_⟩,run,keep,_⟩
    have answer : records P rule src g :=
      fun i => (keep _ (protected_loss P rule _ (valid i))).trans (a i)
    exact (family P rule g src ds tags valid safe answer).mp ⟨o,run⟩
  intro good
  have ok : sound base := by obtain ⟨_,_,law,_⟩ := h; exact law
  obtain ⟨o,run⟩ := (family P rule base src ds tags valid ok a).mpr good
  exact ⟨base,o,h,run,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ _ _ => rfl,
    fun _ e => (e rfl).elim⟩

theorem simultaneous :
    ∃ rule, ∀ pick : Selection, ∃ base, Atlas.serves P B k rule base ∧
      (∀ u, base (issue u) = decisionOf (award pick u)) ∧
      ∀ {I T : Type} (src : I → Origin.Source P sarbash) (ds : I → Int) (tags : I → Field → T)
        (required : Question → Prop), (∀ i, reflects (src i) (byFacts rule)) →
        (improved required base (archive P src ds tags) P B k rule ↔ matching P rule src ds tags) ∧
        ((∃ o, runs (archive P src ds tags) base o) ↔ matching P rule src ds tags) := by
  obtain ⟨law,covers,each,_⟩ := Atlas.universal P
  obtain ⟨rule,all⟩ := each B k
  refine ⟨rule,fun sel => ⟨_,all sel,fun u => changed_issue u sel _,?_⟩⟩
  intro I T src ds tags required valid
  have a : records P rule src (changeLaw sel (applyContext law rule)) :=
    fun i => original_loss P rule (src i) (valid i) _ (covers.1.2 rule) sel
  exact ⟨all_atlas _ _ _ _ _ _ _ _ _ valid (all sel) a,
    family _ _ _ _ _ _ valid (changed_sound sel (covers.1.2 rule).1) a⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
