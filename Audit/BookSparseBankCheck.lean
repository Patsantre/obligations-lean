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
variable (freezeLoss freezeFee : Bool) (x : Shares) (v : Nat × Nat)
variable (required : Question → Prop) (base : Question → Reply)

def branch (upper : Bool) :=
  let w := BookBankGap.result c upper
  BookBankGap.within c d upper &&
    (!freezeLoss || decide ((x.bank : Int) = d + w.2)) &&
    (!freezeFee || decide (v = w))

def accepts :=
  branch c d freezeLoss freezeFee x v false || branch c d freezeLoss freezeFee x v true

def priorData :=
  (freezeLoss = true ↔ required (lossQ c)) ∧ (freezeFee = true ↔ required (chargeQ c)) ∧
  (freezeLoss = true → base (lossQ c) = put (lossQ c) x) ∧
  (freezeFee = true → base (chargeQ c) = put (chargeQ c) v)

theorem from_solution (prior : priorData c freezeLoss freezeFee x v required base)
    (s : Shares) (w : Nat × Nat) (fit : fitsOld c d required base s w) :
    accepts c d freezeLoss freezeFee x v = true := by
  obtain ⟨hl,hf,oldL,oldF⟩ := prior
  obtain ⟨⟨a,b,e⟩,left,right⟩ := fit
  obtain ⟨u,rfl⟩ := (endpoints _ _).mp b
  have eq := e d rfl
  have bd := bounds c s a
  have pass : branch c d freezeLoss freezeFee x v u = true := by
    have bank : freezeLoss = true → x = s := fun h =>
      put_inj ((oldL h).symm.trans (left (hl.mp h)))
    have fee : freezeFee = true → v = BookBankGap.result c u := fun h =>
      put_inj ((oldF h).symm.trans (right (hf.mp h)))
    simp only [branch,BookBankGap.within,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨by omega,?_⟩,?_⟩
    · cases h : freezeLoss
      · exact .inl rfl
      rw [bank h]
      exact .inr (by omega)
    cases h : freezeFee
    · exact .inl rfl
    exact .inr (fee h)
  cases u <;> simp [accepts,pass]
end BankRevision
end Obligations.Audit.BookFill.Sparse
