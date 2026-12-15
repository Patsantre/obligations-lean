import Audit.BookVariableBounds
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem loss_bound (d : Data) (xs : List Point) (b : Nat) (h : allowedAt d xs b) : b ≤ d.loss := by
  obtain ⟨_,after,_,f,⟨a,rows,_⟩,eq⟩ := h
  have endAt : f d.paid = d.loss := rows ⟨d.paid,d.loss⟩ (by simp [anchors])
  have up := a d.received d.paid
  omega

theorem exact_amounts (d : Data) (xs : List Point) (delta : Int) :
    (∃ i, amounts d xs = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2) ↔
      ∃ b, allowedAt d xs b ∧ ((d.loss-b : Nat) : Int) - d.charge = delta := by
  constructor
  · rintro ⟨_,eq,l,u⟩
    unfold amounts at eq
    cases h : range d xs with
    | none => simp [h] at eq
    | some i =>
      simp only [h,Option.map,Option.some.injEq] at eq
      subst_vars
      simp only at l u
      have bounds : i.1 ≤ i.2 := by
        unfold range at h
        cases e : scan start xs <;> simp [e] at h
        rw [← h.2]
        exact h.1.2.2
      have top := loss_bound d xs i.2 ((exact_range ..).mp ⟨i,h,bounds,Nat.le_refl _⟩)
      let b := ((d.loss : Int)-d.charge-delta).toNat
      have cast : (b : Int) = (d.loss : Int)-d.charge-delta := Int.toNat_of_nonneg (by omega)
      exact ⟨b,(exact_range ..).mp ⟨i,h,by omega,by omega⟩,by omega⟩
  · rintro ⟨b,good,rfl⟩
    obtain ⟨i,h,l,u⟩ := (exact_range ..).mpr good
    unfold amounts
    rw [h]
    exact ⟨_,rfl,by simp only; omega,by simp only; omega⟩
end Obligations.Audit.BookVariable
