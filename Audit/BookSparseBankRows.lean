import Audit.BookSparseLocalization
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

abbrev Amount := fun _ : Field => Int
def lossQ : Question := ⟨bank20,PUnit.unit,losses c⟩
def chargeQ : Question := ⟨bank22,PUnit.unit,charges c⟩

def rows : Bool → Entry Field Amount
  | false => ⟨lossQ c,allocation,c.admissible,by
      intro x y _ _ same
      change x = y at same
      rw [same]⟩
  | true => ⟨chargeQ c,liability (some d),by trivial,by
      intro x y _ _ same
      change x = y at same
      rw [same]⟩

variable (required : Question → Prop) (base : Question → Reply)

def fitsOld (s : Shares) (v : Nat × Nat) :=
  BookBankGap.fits c (some d) s v ∧
  (required (lossQ c) → base (lossQ c) = put (lossQ c) s) ∧
  (required (chargeQ c) → base (chargeQ c) = put (chargeQ c) v)

theorem read (h : unified (rows c d) required base) :
    ∃ s v, fitsOld c d required base s v := by
  obtain ⟨g,o,_,fixed,all⟩ := h
  obtain ⟨s,w,e,left⟩ := all false trivial
  obtain ⟨v,u,f,right⟩ := all true trivial
  change Shares at s
  change Nat × Nat at v
  refine ⟨s,v,⟨w.1,u.1,?_⟩,fun h => (fixed _ h).symm.trans e,fun h => (fixed _ h).symm.trans f⟩
  intro t eq
  cases eq
  have a : o .bank = (s.bank : Int) := left .bank _ rfl
  have b : o .bank = d + (v.2 : Int) := right .bank _ rfl
  have z : (s.bank : Int) = d + (v.2 : Int) := a.symm.trans b
  omega
end BankRevision
end Obligations.Audit.BookFill.Sparse
