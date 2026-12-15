import Audit.BookSparseBankJoint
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

def original (s : Origin.Source P sarbash) : Sales.Timed.Revision s.book :=
  ⟨s.book.out,s.book.amount,rfl,rfl,rfl,s.book.now⟩

theorem protected_loss (r : reflects s R) :
    protectedBy P rule (lossQ C) := by
  refine .inr ⟨s,original P s,[],bank20,r,?_⟩
  exact (same_query _ _ _ (distinct_suit .distribution)).symm.trans s.describes.source

theorem original_loss (r : reflects s R) (f : Question → Reply)
    (policy : servesPolicy P sarbash rule f) (sel : Selection) :
    changeLaw sel f (lossQ C) = put (lossQ C) (distribute C N) := by
  let rev := original P s
  have eq := policy.2 s rev r [] bank20
  have e : query (revise s.book rev) [] bank20 = lossQ C :=
    (same_query _ rev _ (distinct_suit .distribution)).symm.trans s.describes.source
  rw [e] at eq
  have ne : (lossQ C).q ≠ paragraph .suit := distinct_suit .distribution
  rw [changeLaw,dif_neg ne,eq]
  have chosen := (Versions.correct s R rev r []).2.2 Topic.distribution
  exact congrArg (fun z => (⟨bank20,PUnit.unit,z⟩ : Reply)) chosen

theorem original_fee (ok : sound base) :
    base (chargeQ C) = put (chargeQ C) (fee s,fee s) := by
  obtain ⟨v,w,eq⟩ := ok (chargeQ C) (show Valid (chargeQ C) from trivial)
  obtain ⟨u,e⟩ := (endpoints C v).mp w.1
  have unique : v = (fee s,fee s) := e.trans (fixed_fee s u)
  exact eq.trans (congrArg (put (chargeQ C)) unique)
end BankRevision
end Obligations.Audit.BookFill.Sparse
