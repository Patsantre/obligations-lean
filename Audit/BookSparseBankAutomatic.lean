import Audit.BookSparseBankKeys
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

def recorded (i : I) := (src i).difference.getD (net P rule (src i))

theorem supplied (valid : ∀ i, reflects (src i) R) (i : I) :
    recorded P rule src i = net P rule (src i) := by
  unfold recorded
  cases h : (src i).difference with
  | none => rfl
  | some n => exact (net_eq n P rule _ (valid i) h).symm

def naturalPlan := archive P src (recorded P rule src) (key P ∘ src)

theorem automatic (valid : ∀ i, reflects (src i) R)
    (ok : sound base) (a : records P rule src base) :
    ∃ o, runs (naturalPlan P rule src) base o :=
  (family _ _ _ _ _ _ valid ok a).mpr ((natural _ _ _ _).mpr (supplied _ _ _ valid))

theorem all_inputs :
    ∃ rule, ∀ pick : Selection, ∃ base, Atlas.serves P B k rule base ∧
      (∀ u, base (issue u) = decisionOf (award pick u)) ∧
      ∀ {I : Type} (src : I → Origin.Source P sarbash),
        (∀ i, reflects (src i) (byFacts rule)) →
        (∃ o, runs (naturalPlan P rule src) base o) ∧
        ∀ ds required, improved required base (archive P src ds (key P ∘ src)) P B k rule ↔
          ∀ i, ds i = net P rule (src i) := by
  obtain ⟨policy,all⟩ := simultaneous P B k
  refine ⟨policy,?_⟩
  intro sel
  obtain ⟨f,serve,hit,test⟩ := all sel
  refine ⟨f,serve,hit,?_⟩
  intro J ss valid
  refine ⟨(test ss _ _ (fun _ => False) valid).2.mpr ?_,?_⟩
  · exact (natural P policy ss _).mpr (supplied P policy ss valid)
  intro ds req
  exact (test ss ds _ req valid).1.trans (natural P policy ss ds)
end BankRevision
end Obligations.Audit.BookFill.Sparse
