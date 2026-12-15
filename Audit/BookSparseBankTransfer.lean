import Audit.BookSparseBankAutomatic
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

variable (next : I → Origin.Source P sarbash)
theorem unchanged (h : ∀ i, Preserved (src i) (next i)) :
    naturalPlan P rule next = naturalPlan P rule src := by
  funext i
  have ref : Versions.bankRef (next i) = Versions.bankRef (src i) := bank_frame (h i)
  have part : Versions.share (next i) R = Versions.share (src i) R := by
    unfold Versions.share
    rw [ref]
    simp only [Origin.docs,(h i).bank]
  have amt : net P rule (next i) = net P rule (src i) := by
    simp only [net,part,fee,(h i).bank]
  have same : key P (next i) = key P (src i) := by
    funext j
    cases j <;> simp only [key,(h i).bank]
  simp only [naturalPlan,archive,recorded,Function.comp_apply,(h i).bank,(h i).observed,amt,same]

open Versions.Catalog
variable {D : Type _} (fs : D → Desk.Form P B) (locks : D → Bool)
def reads (g : Question → Reply) :=
  ∃ ts : ∀ i, OriginTrace.File (fs i) sarbash,
    ∀ {I : Type} (ix : I → D ⊕ OpenFile P sarbash),
      ∃ o, runs (naturalPlan P rule (addOpen (OriginTrace.sources ts) ∘ ix)) g o

theorem initial (h : Atlas.complete fs locks rule base)
    (all : ∀ {I : Type} (src : I → Origin.Source P sarbash),
      (∀ i, reflects (src i) R) → ∃ o, runs (naturalPlan P rule src) base o) :
    reads P B rule fs base := by
  obtain ⟨ts,after,_,keep,_⟩ := h
  refine ⟨ts,?_⟩
  intro J ix
  have old := unchanged P rule (addOpen (OriginTrace.sources ts) ∘ ix) (after ∘ ix)
    (fun i => (keep (ix i)).2.1.1)
  rw [← old]
  exact all _ fun i => (keep (ix i)).2.2
end BankRevision
end Obligations.Audit.BookFill.Sparse
