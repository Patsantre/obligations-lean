import Audit.BookSparseBankAtlas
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
theorem origin_of_charge (h : protectedBy P rule (chargeQ c)) :
    ∃ src : Origin.Source P sarbash, c.charge = (Origin.bankData src.bank).charge := by
  rcases h with suit|⟨src,rev,xs,j,_,e⟩
  · cases suit
  have num : leader j = bank22 := congrArg Question.q e
  have root : leader j = j := by
    rcases split_rows j with f|rfl|⟨t,rfl⟩
    · rw [num] at f
      cases f
    · rfl
    cases t <;> rfl
  have eq := root.symm.trans num
  subst j
  have ne : bank22 ≠ paragraph .suit := distinct_suit .liability
  rw [query_stable _ _ _ ne,← same_query _ _ _ ne,src.fee] at e
  have inj (a b : Assessment Account Unit)
      (w : (⟨bank22,PUnit.unit,a⟩ : Question) = ⟨bank22,PUnit.unit,b⟩) : a = b := by
    injection w
  exact ⟨src,congrArg Assessment.history (inj _ _ e.symm)⟩

theorem unprotected (cap : c.charge.available ≠ none) : ¬protectedBy P rule (chargeQ c) := by
  intro h
  obtain ⟨src,e⟩ := origin_of_charge c P rule h
  exact cap (congrArg Account.available e)

theorem real_choices (h : Atlas.serves P B k rule base) :
    improved (fun _ => False) base (plans fixedShares d) P B k rule ↔ d = -1 ∨ d = -9 := by
  have no : ¬protectedBy P rule charge := unprotected fixedShares P rule (by decide)
  rw [fixed_atlas _ _ _ _ _ _ _ h]
  simp [no]
end BankRevision
end Obligations.Audit.BookFill.Sparse
