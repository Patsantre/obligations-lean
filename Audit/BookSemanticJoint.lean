import Audit.BookSemanticModel
namespace Obligations.Audit.BookSemantic
open BookUnified BookBeneficiary Consistency
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def realizes (a : Input) (o : Allocation) :=
  feasible a o ∧ ∀ n k v, applicable a n k v → value o k = v

theorem realization (a : Input) (v : validHistory a.history.rows) :
    realizes a (witness a.history.rows) := by
  let xs := a.history.rows
  let f := lower (anchors 450 50 xs)
  have h : extendsRows f (anchors 450 50 xs) := interpolates _ v.2
  have pair : extendsRows f (anchors 450 50 []) := by
    intro r hr
    apply h
    simp [anchors] at hr ⊢
    exact hr.imp_right Or.inl
  have plan := construct a.reading a.history.part a.history.objected a.history.intact a.history.yes
    a.history.seq xs v
  obtain ⟨cert,bank,paid,_⟩ := plan
  have amax : f 420 ≤ 50 := by
    have e : f 450 = 50 := h ⟨450,50⟩ (by simp [anchors])
    have u : f 420 ≤ f 450 + (420-450) := lower_allowed _ 420 450
    omega
  have eq : burden (answer xs) = f contribution := by
    change (50 - (50 - (f 420 : Int))).toNat = f 420
    rw [show (50 : Int) - (50 - (f 420 : Int)) = f 420 by omega]
    simp
  rw [eq] at bank
  refine ⟨⟨cert,bank,paid,lower_allowed _,pair,admissible _ _ _ _ (lower_allowed _) pair⟩,?_⟩
  intro n k z rule
  cases n with
  | record r =>
    obtain ⟨mem,rfl,rfl⟩ := rule
    exact congrArg Int.ofNat (h r (by simp [anchors,xs,mem]))
  | initial =>
    obtain ⟨rfl,rfl⟩ := rule
    exact congrArg Int.ofNat (h ⟨0,0⟩ (by simp [anchors]))
  | fullPayment =>
    obtain ⟨rfl,rfl⟩ := rule
    exact congrArg Int.ofNat (h ⟨450,50⟩ (by simp [anchors]))
  | split =>
    obtain ⟨rfl,rfl⟩ := rule
    change (50 - (f 420 : Int)) + f 420 = 50
    omega

theorem joint105 : JointlyRealizable model := by
  intro a ha
  exact ⟨witness a.history.rows,realization a (valid _ ha.2.2)⟩

theorem compatible105 : Compatible model := joint_implies_compatible _ joint105
end Obligations.Audit.BookSemantic
