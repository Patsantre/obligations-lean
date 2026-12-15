import Audit.BookReconcileLogAppend
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem idempotent (ys out : List Refund) (t : Moment)
    (h : restorationRows ys t = .ok out) : restorationRows out t = .ok out := by
  have clean : ∀ a ∈ out, (byTime a.2.atTime t && decide (a.2.amount > 0)) = true := by
    intro a m
    exact (List.mem_filter.mp ((membership ys out t h a).mp m)).2
  have e : filtered out t = out := by
    clear h
    induction out with
    | nil => rfl
    | cons a out ih =>
      have head := clean a (.head _)
      have tail := ih (fun b m => clean b (.tail _ m))
      simp [filtered,List.filter_cons,head] at tail ⊢
      exact tail
  rw [rows,e]
  rw [rows] at h
  exact fixed _ _ _ h rfl

theorem canonical (xs : List Back) (ys out : List Refund)
    (h : restorationRows ys actual.cut = .ok out) :
    same (merge xs ys) (merge xs out) := by
  intro a vis
  simp only [merge,ChoiceLossBook.mem_append]
  apply or_congr_right
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨b,m,rfl⟩
    exact ⟨b,(membership ys out _ h b).mpr ((chosen ys b).mpr ⟨m,vis⟩),rfl⟩
  rintro ⟨b,m,rfl⟩
  exact ⟨b,((chosen ys b).mp ((membership ys out _ h b).mp m)).1,rfl⟩

end Obligations.Audit.BookReconcileLog
