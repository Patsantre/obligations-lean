import Audit.BookSemanticJoint
namespace Obligations.Audit.BookSemantic
open BookUnified BookBeneficiary Consistency
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def accepts (a : Input) (d : Int) :=
  joint a.reading a.history.part a.history.objected a.history.intact a.history.yes
    a.history.seq a.history.rows d

theorem projection (a : Input) (ha : model.admissible a) (d : Int) :
    (∃ o, realizes a o ∧ o.delta = d) ↔ accepts a d := by
  constructor
  · rintro ⟨o,⟨⟨cert,bank,paid,mono,_,alloc⟩,rules⟩,rfl⟩
    have split : o.delta + (o.share contribution : Int) = 50 :=
      rules .split .combined 50 ⟨rfl,rfl⟩
    have e : o.share contribution = burden o.delta := by
      unfold burden
      rw [show 50 - o.delta = (o.share contribution : Int) by omega]
      simp
    rw [e] at bank
    refine ⟨cert,bank,paid,(valid _ ha.2.2).1,o.share,⟨mono,?_,alloc⟩,e⟩
    intro r hr
    simp only [anchors,List.mem_cons] at hr
    rcases hr with rfl | rfl | member
    · have h : (o.share 0 : Int) = 0 := rules .initial _ _ ⟨rfl,rfl⟩
      change o.share 0 = 0
      omega
    · have h : (o.share 450 : Int) = 50 := rules .fullPayment _ _ ⟨rfl,rfl⟩
      change o.share 450 = 50
      omega
    · have h : (o.share r.reimbursed : Int) = r.attributable :=
        rules (.record r) _ _ ⟨member,rfl,rfl⟩
      omega
  · rintro ⟨cert,bank,paid,_,f,⟨mono,rows,alloc⟩,e⟩
    rw [← e] at bank
    refine ⟨⟨d,f⟩,⟨⟨cert,bank,paid,mono,?_,alloc⟩,?_⟩,rfl⟩
    · intro r hr
      apply rows
      simp [anchors] at hr ⊢
      exact hr.imp_right Or.inl
    intro n k z h
    cases n with
    | record r =>
      obtain ⟨mem,rfl,rfl⟩ := h
      exact congrArg Int.ofNat (rows r (by simp [anchors,mem]))
    | initial =>
      obtain ⟨rfl,rfl⟩ := h
      exact congrArg Int.ofNat (rows ⟨0,0⟩ (by simp [anchors]))
    | fullPayment =>
      obtain ⟨rfl,rfl⟩ := h
      exact congrArg Int.ofNat (rows ⟨450,50⟩ (by simp [anchors]))
    | split =>
      obtain ⟨rfl,rfl⟩ := h
      have lim := (BookCoercion.verified_exact ..).mp cert
      change d + (f contribution : Int) = 50
      rw [e]
      unfold burden
      rw [Int.toNat_of_nonneg (by omega)]
      omega

theorem exhaustive (a : Input) (ha : model.admissible a) (d : Int) :
    d ∈ solutions a.history.rows ↔ ∃ o, realizes a o ∧ o.delta = d := by
  rw [projection a ha]
  exact all_answers ..
end Obligations.Audit.BookSemantic
