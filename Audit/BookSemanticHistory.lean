import Audit.BookUnifiedSolve
namespace Obligations.Audit.BookSemantic
open BookUnified BookBeneficiary Consistency
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Chronology runs from the oldest observation to the newest. -/
inductive Trace : Point → List Point → Prop where
  | finish (p : Point) (paid : p.reimbursed ≤ 420) (total : p.attributable ≤ 50)
      (room : 50 - p.attributable ≤ 450 - p.reimbursed) : Trace p []
  | next (p q : Point) (xs : List Point) (forward : p.reimbursed ≤ q.reimbursed)
      (mono : p.attributable ≤ q.attributable)
      (step : q.attributable - p.attributable ≤ q.reimbursed - p.reimbursed)
      (tail : Trace q xs) : Trace p (q::xs)

theorem sound (p : Point) (xs : List Point) (h : Trace p xs) :
    (∀ x ∈ p::xs, x.reimbursed ≤ 420) ∧
    compatible (p :: ⟨450,50⟩ :: xs) ∧
    (∀ x ∈ p::⟨450,50⟩::xs, p.reimbursed ≤ x.reimbursed) := by
  induction h with
  | finish p a b c =>
    simp [compatible,BookBeneficiary.fits]
    omega
  | next p q xs forward mono step _tail ih =>
    obtain ⟨paid,ok,first⟩ := ih
    have cap := paid q (by simp)
    have early (x : Point) (hx : x ∈ ⟨450,50⟩::q::xs) :
        x ∈ q::⟨450,50⟩::xs := by simp at hx ⊢; exact hx.elim (fun e => Or.inr (Or.inl e)) (fun e => e.elim Or.inl (fun m => Or.inr (Or.inr m)))
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · omega
      exact paid _ m
    · intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
      · unfold BookBeneficiary.fits; omega
      · have hb0 := first _ (early _ mb)
        have hb := ok q (by simp) _ (early _ mb)
        unfold BookBeneficiary.fits at *
        omega
      · have ha0 := first _ (early _ ma)
        have ha := ok _ (early _ ma) q (by simp)
        unfold BookBeneficiary.fits at *
        omega
      · exact ok _ (early _ ma) _ (early _ mb)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact Nat.le_refl _
      exact Nat.le_trans forward (first _ (early _ m))

theorem valid (xs : List Point) (h : Trace ⟨0,0⟩ xs) : validHistory xs := by
  obtain ⟨bound,hist,_⟩ := sound _ _ h
  exact ⟨fun x m => bound x (List.mem_cons_of_mem _ m),hist⟩
end Obligations.Audit.BookSemantic
