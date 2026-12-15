import Audit.BookVariablePlan
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def admissible (d : Data) (xs : List Point) :=
  ∃ p, scan start xs = some p ∧ p.reimbursed ≤ d.received ∧ d.received ≤ d.paid ∧
    step p ⟨d.paid,d.loss⟩ ∧
    ∀ b, d.fixed = some b → step p ⟨d.received,b⟩ ∧ step ⟨d.received,b⟩ ⟨d.paid,d.loss⟩

theorem exists_iff (d : Data) (xs : List Point) :
    (∃ b, allowedAt d xs b) ↔ admissible d xs := by
  constructor
  · rintro ⟨b,⟨p,h,l⟩,u,known,f⟩
    obtain ⟨i,j⟩ := (interpolate _ _ _ _ _ _ h l u).mp f
    refine ⟨p,h,l,u,trans _ _ _ i j,?_⟩
    intro n e
    rw [← known n e]
    exact ⟨i,j⟩
  · rintro ⟨p,h,l,u,endAt,known⟩
    cases e : d.fixed with
    | some b =>
      exact ⟨b,⟨p,h,l⟩,u,by simp [e],(interpolate _ _ _ _ _ _ h l u).mpr (known b e)⟩
    | none =>
      let b := max p.attributable (d.loss - (d.paid-d.received))
      refine ⟨b,⟨p,h,l⟩,u,by simp [e],(interpolate _ _ _ _ _ _ h l u).mpr ?_⟩
      simp only [step,b] at *
      omega

theorem meaningful (d : Data) (xs : List Point) (i : Int × Int) (h : amounts d xs = some i) :
    i.1 ≤ i.2 := by
  unfold amounts range at h
  cases e : scan start xs <;> simp [e] at h
  obtain ⟨_,⟨⟨_,_,u⟩,rfl⟩,rfl⟩ := h
  simp only
  omega

theorem available (d : Data) (xs : List Point) :
    (∃ i, amounts d xs = some i) ↔ admissible d xs := by
  rw [← exists_iff]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨b,ok,_⟩ := (exact_amounts d xs i.1).mp ⟨i,h,by omega,meaningful d xs i h⟩
    exact ⟨b,ok⟩
  · rintro ⟨b,ok⟩
    obtain ⟨i,h,_⟩ := (exact_amounts d xs _).mpr ⟨b,ok,rfl⟩
    exact ⟨i,h⟩
end Obligations.Audit.BookVariable
