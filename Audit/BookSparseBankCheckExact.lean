import Audit.BookSparseBankCheck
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

theorem reconstruct (ok : sound base) (prior : priorData c freezeLoss freezeFee x v required base)
    (u : Bool) (pass : branch c d freezeLoss freezeFee x v u = true) :
    ∃ s w, fitsOld c d required base s w := by
  obtain ⟨hl,hf,oldL,oldF⟩ := prior
  simp only [branch,BookBankGap.within,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨l,r⟩,left⟩,right⟩ := pass
  let w := BookBankGap.result c u
  have fee (h : required (chargeQ c)) : base (chargeQ c) = put (chargeQ c) w := by
    have lock := hf.mpr h
    have eq : v = w := right.resolve_left (by simp [lock])
    exact (oldF lock).trans (congrArg (put (chargeQ c)) eq)
  have legal := (endpoints c w).mpr ⟨u,rfl⟩
  by_cases hold : required (lossQ c)
  · have lock := hl.mpr hold
    have old := oldL lock
    obtain ⟨z,a,e⟩ := ok (lossQ c) c.admissible
    cases put_inj (old.symm.trans e)
    have part : (x.bank : Int) = d + w.2 := left.resolve_left (by simp [lock])
    refine ⟨x,w,⟨a.1,legal,?_⟩,fun _ => old,fee⟩
    intro m eq
    cases eq
    omega
  let n := (d + w.2).toNat
  have cast : (n : Int) = d + w.2 := Int.toNat_of_nonneg (by dsimp [w]; omega)
  obtain ⟨good,amount⟩ := realize c n (by dsimp [w] at cast; omega) (by dsimp [w] at cast; omega)
  refine ⟨_,w,⟨good,legal,?_⟩,fun h => (hold h).elim,fee⟩
  intro m eq
  cases eq
  rw [amount]
  omega

theorem accepts_exact (ok : sound base) (prior : priorData c freezeLoss freezeFee x v required base) :
    accepts c d freezeLoss freezeFee x v = true ↔ unified (rows c d) required base := by
  rw [exact_old _ _ _ _ ok]
  constructor
  · intro test
    rcases (Bool.or_eq_true ..).mp test with yes|yes
    · exact reconstruct _ _ _ _ _ _ _ _ ok prior false yes
    exact reconstruct _ _ _ _ _ _ _ _ ok prior true yes
  rintro ⟨s,w,fit⟩
  exact from_solution _ _ _ _ _ _ _ _ prior s w fit
end BankRevision
end Obligations.Audit.BookFill.Sparse
