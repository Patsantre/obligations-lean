import Audit.BookReconcileLogSuccess
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem chosen (ys : List Refund) (a : Refund) :
    a ∈ filtered ys actual.cut ↔ a ∈ ys ∧ visible (right a) = true := by
  rw [selected]
  simp [visible,internal,amount,stamp,right]

theorem inside (xs : List Back) (ys : List Refund) (a : Refund) (m : a ∈ ys) :
    right a ∈ merge xs ys := by
  rw [merge,ChoiceLossBook.mem_append]
  exact .inr (List.mem_map_of_mem _ m)

theorem captured (xs : List Back) (ys : List Refund) (ok : admitted (merge xs ys)) :
    ∃ out, restorationRows ys actual.cut = .ok out.reverse ∧ once out ∧
      ∀ a, a ∈ out ↔ a ∈ filtered ys actual.cut := by
  rw [rows]
  apply normalize
  intro a ma b mb e
  obtain ⟨m,v⟩ := (chosen _ _).mp ma
  obtain ⟨n,w⟩ := (chosen _ _).mp mb
  have same := (ok _ (inside xs ys a m) v).2 _ (inside xs ys b n) w e (.inl rfl)
  exact Prod.ext e (Sum.inr.inj (congrArg Prod.snd same))

theorem separate (xs : List Back) (ys out : List Refund) (ok : admitted (merge xs ys))
    (eq : restorationRows ys actual.cut = .ok out) :
    reusedReceipt out xs actual.cut = false := by
  rw [rows] at eq
  have mem := (complete _ _ _ eq (by simp [agrees])).2
  cases h : reusedReceipt out xs actual.cut
  · rfl
  obtain ⟨a,ma,k⟩ := List.any_eq_true.mp h
  obtain ⟨b,mb,z⟩ := List.any_eq_true.mp k
  simp only [Bool.and_eq_true,decide_eq_true_iff] at z
  obtain ⟨⟨e,p⟩,atCut⟩ := z
  have sel : a ∈ filtered ys actual.cut := ((mem a).mp ma).resolve_left (by simp)
  obtain ⟨m,v⟩ := (chosen _ _).mp sel
  have good : visible (left b) = true := by
    simp [visible,through,left,stamp,internal,byTime] at atCut ⊢
    exact atCut
  have inX : left b ∈ merge xs ys :=
    List.mem_append_of_mem_left _ (List.mem_map_of_mem left mb)
  have impossible := (ok _ inX good).2 _ (inside xs ys a m) v e
    (.inr ⟨p,((selected _ _ _).mp sel).2.2⟩)
  cases congrArg Prod.snd impossible

end Obligations.Audit.BookReconcileLog
