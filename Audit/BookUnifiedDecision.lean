import Audit.BookUnifiedBank
namespace Obligations.Audit.BookUnified
open BookBeneficiary BookCashBankTests BookBankGap
open PersonalLiquidationConsistency (Sequence)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def accept (xs : List Point) (d : Int) :=
  decide (0 ≤ d ∧ d ≤ 30) &&
  xs.all (fun r => decide (r.reimbursed ≤ contribution)) &&
  BookBridge.curve (dossier xs d) contribution

def joint (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
    (xs : List Point) (d : Int) :=
  BookCoercion.verified mode part objected intact yes seq d ∧
  BookBankGap.fits actual (some d) (assigned 50 (burden d)) (result actual false) ∧
  BookBridge.funded .full [] (dossier xs d) contribution 0 ∧
  (∀ r ∈ xs, r.reimbursed ≤ contribution) ∧
  ∃ f, consistent 450 50 xs f ∧ f contribution = burden d

theorem decision (mode : BookCoercion.Reading) (part objected intact yes : Bool)
    (seq : Sequence) (xs : List Point) (d : Int) :
    accept xs d = true ↔ joint mode part objected intact yes seq xs d := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    BookBridge.curve_iff',joint,BookCoercion.verified_exact]
  constructor
  · rintro ⟨⟨⟨l,u⟩,prev⟩,_,_,f,h,k⟩
    refine ⟨⟨l,u⟩,shares105 d l u,⟨?_,?_⟩,prev,f,h,k⟩
    · simp [BookRecourse.explains]
    · exact Nat.le_refl 420
  · rintro ⟨ok,_,_,prev,f,h,k⟩
    exact ⟨⟨ok,prev⟩,show 420 ≤ 450 by decide,fun r m =>
      Nat.le_trans (prev r m) (show 420 ≤ 450 by decide),f,h,k⟩
end Obligations.Audit.BookUnified
