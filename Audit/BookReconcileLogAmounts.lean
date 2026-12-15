import Audit.BookReconcileLogFold
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem fields (a : Refund) (t : Moment) (vis : visible (right a) = true)
    (ok : eligible (right a) = true) :
    weight t Credit.bank (right a) = charge a .guarantor .capital t ∧
    weight t Credit.principal (right a) = charge a .principal .capital t ∧
    weight t Credit.expense (right a) = charge a .principal (.expense "кредит") t := by
  have pos : 0 < a.2.amount := by
    simp [visible,right,internal,amount,stamp] at vis
    exact vis.2
  simp only [weight,vis,true_and]
  obtain ⟨id,v,h,s,n⟩ := a
  cases v <;> cases h <;>
    simp [eligible,amount,stamp,right,credit,charge,BookRecoup.start,Nat.ne_of_gt pos] at ok ⊢
  rename_i name
  rw [ok.2.1]
  simp

def matchesAt (xs : List Back) (ys out : List Refund) (t : Moment) :=
  let z := state (merge xs ys) t
  restoredBy out .guarantor .capital t = z.bank ∧
  restoredBy out .principal .capital t = z.principal ∧
  restoredBy out .principal (.expense "кредит") t = z.expense

theorem allTimes (xs : List Back) (ys : List Refund) (ok : admitted (merge xs ys)) :
    ∃ out, restorationRows ys actual.cut = .ok out ∧
      reusedReceipt out xs actual.cut = false ∧ ∀ t, matchesAt xs ys out t := by
  obtain ⟨out,eq,u,mem⟩ := captured xs ys ok
  refine ⟨_,eq,separate _ _ _ ok eq,fun t => ?_⟩
  have sums (a : Refund) (m : a ∈ out) :=
    let h := (chosen _ _).mp ((mem a).mp m)
    fields a t h.2 (ok _ (inside xs ys a h.1) h.2).1
  refine ⟨?_,?_,?_⟩
  · exact (fold out _ _ t Credit.bank u (fun a m => (sums a m).1)).trans
      (sameTotal xs ys out t _ (fun _ => rfl) mem).symm
  · exact (fold out _ _ t Credit.principal u (fun a m => (sums a m).2.1)).trans
      (sameTotal xs ys out t _ (fun _ => rfl) mem).symm
  · exact (fold out _ _ t Credit.expense u (fun a m => (sums a m).2.2)).trans
      (sameTotal xs ys out t _ (fun _ => rfl) mem).symm

end Obligations.Audit.BookReconcileLog
