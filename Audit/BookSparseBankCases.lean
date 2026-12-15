import Audit.BookSparseBankFit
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

open Revision
abbrev charge := chargeQ fixedShares
abbrev fixedLoss := lossQ fixedShares
def holdCharge (q : Question) := q = charge
def prior (base : Question → Reply) :=
  sound base ∧ base charge = put charge (4,3)

theorem prior_exists : ∃ base, prior base := by
  have good : Legal charge (4,3) :=
    (charge_witness fixedShares _).mpr ((endpoints fixedShares _).mpr ⟨false,rfl⟩)
  obtain ⟨base,law,h⟩ := extend_rule (fun _ : Unit => charge) (fun _ => put charge (4,3))
    (fun _ _ _ => rfl) (fun _ => ⟨_,good,rfl⟩)
  exact ⟨base,law,h ()⟩

theorem computed (required : Question → Prop) (base : Question → Reply) (ok : sound base) :
    unified (rows fixedShares d) required base ↔
      (d = -1 ∧ (required charge → base charge = put charge (4,3))) ∨
      (d = -9 ∧ (required charge → base charge = put charge (12,11))) := by
  have fixed : base fixedLoss = put fixedLoss ⟨2,1,0⟩ := by
    obtain ⟨x,w,e⟩ := ok fixedLoss fixedShares.admissible
    change Shares at x
    have eq : (⟨2,1,0⟩ : Shares) = x := w.1.2 _ rfl
    subst x
    exact e
  rw [exact_old _ _ _ _ ok]
  constructor
  · rintro ⟨s,v,⟨a,b,eq⟩,_,pin⟩
    have share : (⟨2,1,0⟩ : Shares) = s := a.2 _ rfl
    subst s
    obtain ⟨u,rfl⟩ := (endpoints _ _).mp b
    cases u
    · exact .inl ⟨(eq d rfl).symm,pin⟩
    exact .inr ⟨(eq d rfl).symm,pin⟩
  have w : GuaranteeLossConsistency.model.possible (losses fixedShares) ⟨2,1,0⟩ :=
    ⟨fixedShares.admissible.2 _ rfl,by intro x e; cases e; rfl⟩
  rintro (⟨rfl,pin⟩|⟨rfl,pin⟩)
  · exact ⟨_,_,⟨w,(endpoints fixedShares _).mpr ⟨false,rfl⟩,by intro z e; cases e; rfl⟩,
      fun _ => fixed,pin⟩
  exact ⟨_,_,⟨w,(endpoints fixedShares _).mpr ⟨true,rfl⟩,by intro z e; cases e; rfl⟩,
    fun _ => fixed,pin⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
