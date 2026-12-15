import Audit.BookReconcileLogCanonical
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
open BookCoercion (Reading)
open BookAuthorArchive (Queries asks)
open BookUnified (burden)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (qs : Queries)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

def normalized (out : List Refund) :=
  restorationRows ys actual.cut = .ok out ∧ restorationRows out actual.cut = .ok out ∧
  reusedReceipt out xs actual.cut = false ∧
  state (merge xs ys) = state (merge xs out) ∧
  (∀ (f : IndependentGuarantee.Variation.File String String) (doc : Dossier String String),
    assess f (account xs) {doc with restored := ys} actual.cut =
    assess f (account xs) {doc with restored := out} actual.cut)

theorem reduce105 :
    check mode date d court (merge xs ys) rs x c u v qs = true ↔
      ∃ out, normalized xs ys out ∧ reconciled mode date d court qs xs out rs x c u v := by
  rw [check_exact]
  constructor
  · intro h
    obtain ⟨out,eq,sep,_⟩ := allTimes xs ys h.1
    have same := canonical xs ys out eq
    have fixed := idempotent ys out _ eq
    refine ⟨out,⟨eq,fixed,sep,stable _ _ same,fun f doc =>
      sameAssessment f _ _ _ _ (eq.trans fixed.symm)⟩,?_⟩
    rw [← exact105,check_exact]
    exact (unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ same (fun _ _ => Iff.rfl)).mp h
  rintro ⟨out,⟨eq,_⟩,h⟩
  rw [← exact105,check_exact] at h
  exact (unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ (canonical _ _ _ eq) (fun _ _ => Iff.rfl)).mpr h

end Obligations.Audit.BookReconcileLog
