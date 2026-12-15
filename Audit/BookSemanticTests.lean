import Audit.BookSemanticGap
namespace Obligations.Audit.BookSemantic
open BookUnified BookBeneficiary Consistency
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def chronological (p : Point) : List Point → Bool
  | [] => decide (p.reimbursed ≤ 420 ∧ p.attributable ≤ 50 ∧
      50 - p.attributable ≤ 450 - p.reimbursed)
  | q::xs => decide (p.reimbursed ≤ q.reimbursed ∧ p.attributable ≤ q.attributable ∧
      q.attributable - p.attributable ≤ q.reimbursed - p.reimbursed) && chronological q xs

theorem chronology (p : Point) (xs : List Point) :
    chronological p xs = true ↔ Trace p xs := by
  induction xs generalizing p with
  | nil =>
    simp [chronological]
    constructor
    · rintro ⟨a,b,c⟩; exact .finish _ a b c
    · intro h; cases h with | finish _ a b c => exact ⟨a,b,c⟩
  | cons q xs ih =>
    simp only [chronological,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨⟨a,b,c⟩,d⟩; exact .next _ _ _ a b c d
    · intro h; cases h with | next _ _ _ a b c d => exact ⟨⟨a,b,c⟩,d⟩

def sample (r : BookCoercion.Reading) (xs : List Point) : Input :=
  ⟨⟨true,false,true,true,.simultaneous,xs⟩,BookBankGap.actual.cut,BookBankGap.actual.known,r⟩

theorem nonempty (r : BookCoercion.Reading) :
    model.admissible (sample r [firstRecord]) := by
  exact ⟨rfl,rfl,(chronology _ [firstRecord]).mp (by decide)⟩

theorem unresolved (r : BookCoercion.Reading) :
    model.gap (sample r [firstRecord]) (.principal contribution) := by
  apply (gap_iff _ (nonempty r)).mpr
  change openShare [firstRecord] = true
  rw [openShare,narrowed]
  decide

theorem resolved (r : BookCoercion.Reading) :
    ¬ model.gap (sample r [firstRecord,⟨420,30⟩]) (.principal contribution) := by
  rintro ⟨_,_,_,_,both,ne⟩
  have h := both (.record ⟨420,30⟩) _ _ ⟨by simp [sample],rfl,rfl⟩
  exact ne (h.1.trans h.2.symm)
end Obligations.Audit.BookSemantic
