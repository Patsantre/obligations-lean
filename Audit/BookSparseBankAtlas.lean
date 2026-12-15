import Audit.BookSparseBankFragment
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

theorem combined (h : Atlas.serves P B k rule base) :
    improved required base (plans c d) P B k rule ↔
      unified (rows c d) (lock (protectedBy P rule) required) base := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  rw [reconstruction _ _ _ _ _ _ _ h,← finite_locks _ _ _ ok required,← joined_exact,transfer]

theorem exact_atlas (h : Atlas.serves P B k rule base) :
    improved required base (plans c d) P B k rule ↔
      ∃ s v, fitsOld c d (lock (protectedBy P rule) required) base s v := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  rw [combined _ _ _ _ _ _ _ _ h,exact_old _ _ _ _ ok]

theorem fixed_atlas (h : Atlas.serves P B k rule base) :
    improved required base (plans fixedShares d) P B k rule ↔
      (d = -1 ∧ (protectedBy P rule charge ∨ required charge →
        base charge = put charge (4,3))) ∨
      (d = -9 ∧ (protectedBy P rule charge ∨ required charge →
        base charge = put charge (12,11))) := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  rw [combined _ _ _ _ _ _ _ _ h,computed _ _ _ ok]
  rfl

theorem locked_atlas (h : Atlas.serves P B k rule base)
    (keep : protectedBy P rule charge ∨ required charge) :
    (improved required base (plans fixedShares (-1)) P B k rule ∨
      improved required base (plans fixedShares (-9)) P B k rule) ∧
    ¬(improved required base (plans fixedShares (-1)) P B k rule ∧
      improved required base (plans fixedShares (-9)) P B k rule) := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  obtain ⟨v,w,eq⟩ := ok charge (show Valid charge from trivial)
  obtain ⟨u,e⟩ := (endpoints fixedShares v).mp w.1
  simp only [fixed_atlas _ _ _ _ _ _ _ h,keep,true_implies]
  have no : put charge (4,3) ≠ put charge (12,11) := by
    intro same
    have bad : ((4,3) : Nat × Nat) = (12,11) := put_inj same
    contradiction
  cases u <;> subst v
  · change base charge = put charge (4,3) at eq
    simp [eq,no]
  change base charge = put charge (12,11) at eq
  simp [eq,Ne.symm no]

end BankRevision
end Obligations.Audit.BookFill.Sparse
