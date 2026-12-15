import Audit.BookSparseBankRows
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

variable (required : Question → Prop) (base : Question → Reply)

theorem installPair (ok : sound base) (s : Shares) (v : Nat × Nat)
    (h : fitsOld c d required base s v) :
    unified (rows c d) required base := by
  obtain ⟨⟨a,b,eq⟩,holdL,holdC⟩ := h
  have loss : Legal (lossQ c) s := GuaranteeLossConsistency.loss_witness _ c.admissible _ a
  have charge : Legal (chargeQ c) v := (charge_witness c v).mpr b
  letI : DecidableEq Question := Classical.typeDecidableEq _
  let g (q : Question) := if q = lossQ c then put (lossQ c) s
    else if q = chargeQ c then put (chargeQ c) v else base q
  refine ⟨g,BookBankGap.sheet s v,?_,?_,?_⟩
  · intro q good
    dsimp only [g]
    split
    · subst q; exact ⟨s,loss,rfl⟩
    split
    · subst q; exact ⟨v,charge,rfl⟩
    exact ok _ good
  · intro q fix
    dsimp only [g]
    split
    · subst q; exact (holdL fix).symm
    split
    · subst q; exact (holdC fix).symm
    rfl
  rintro (_|_) _
  · refine ⟨s,loss,if_pos rfl,?_⟩
    rintro (_|_|_|_|_) z h <;> first | exact Option.some.inj h | cases h
  have ne : chargeQ c ≠ lossQ c := by
    intro e
    have bad : (21 : Nat) = 19 := congrArg (fun q => q.q.2.val) e
    exact (by decide : (21 : Nat) ≠ 19) bad
  refine ⟨v,charge,?_,?_⟩
  · change g (chargeQ c) = put (chargeQ c) v
    simp [g,ne]
  rintro (_|_|_|_|_) z h
  · have e := eq d rfl
    change some (d + (v.2 : Int)) = some z at h
    change (s.bank : Int) = z
    rw [← Option.some.inj h]
    omega
  all_goals first | exact Option.some.inj h | cases h

theorem exact_old (ok : sound base) :
    unified (rows c d) required base ↔ ∃ s v, fitsOld c d required base s v :=
  ⟨read c d required base,by rintro ⟨s,v,h⟩; exact installPair c d required base ok s v h⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
