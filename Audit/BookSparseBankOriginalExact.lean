import Audit.BookSparseBankOriginal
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

def net (rule : PolicyByFacts) (s : Origin.Source P sarbash) : Int :=
  (Versions.share s (byFacts rule) : Int) - fee s

theorem net_eq (r : reflects s R) (record : s.difference = some d) : net P rule s = d := by
  have eq := r.2 d record
  unfold net
  omega

theorem retained (r : reflects s R) (h : Atlas.serves P B k rule base)
    (answer : base (lossQ C) = put (lossQ C) (distribute C N)) :
    improved required base (plans C d) P B k rule ↔ d = net P rule s := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  have choice := original_fee P base s ok
  have bounds := ((amount_exact ..).mp (Versions.legal s R r)).1
  obtain ⟨w,part⟩ := realize C N bounds.1 bounds.2
  rw [exact_atlas _ _ _ _ _ _ _ _ h]
  constructor
  · rintro ⟨x,v,⟨_,b,eq⟩,left,_⟩
    have same : x = distribute C N :=
      put_inj ((left (.inl (protected_loss P rule s r))).symm.trans answer)
    obtain ⟨u,e⟩ := (endpoints _ _).mp b
    have amt : v = (fee s,fee s) := e.trans (fixed_fee s u)
    have calcNet := (eq d rfl).symm
    rw [same,part,amt] at calcNet
    exact calcNet
  intro eq
  refine ⟨_,_,⟨w,(endpoints C _).mpr ⟨false,(fixed_fee s false).symm⟩,?_⟩,
    fun _ => answer,fun _ => choice⟩
  intro n e
  cases e
  rw [part]
  exact eq.symm
end BankRevision
end Obligations.Audit.BookFill.Sparse
