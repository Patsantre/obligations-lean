import Audit.BookWitnessTests
import Audit.BookSemanticTests
namespace Obligations.Audit.BookCurve
open BookUnified BookBeneficiary BookSemantic Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def allocate (f : Nat → Nat) : Allocation := ⟨50 - (f 420 : Int),f⟩

theorem extend (a : Input) (f : Nat → Nat) (h : allowed f)
    (rows : extendsRows f (anchors 450 50 a.history.rows)) :
    realizes a (allocate f) := by
  have e : f 450 = 50 := rows ⟨450,50⟩ (by simp [anchors])
  have lo := h 450 420
  have hi := h 420 450
  let d := 50 - (f 420 : Int)
  have hd : 0 ≤ d ∧ d ≤ 30 := by omega
  have eq : burden d = f contribution := by
    change (50 - (50 - (f 420 : Int))).toNat = f 420
    rw [show (50 : Int) - (50 - (f 420 : Int)) = f 420 by omega]
    simp
  have bank := shares105 d hd.1 hd.2
  rw [eq] at bank
  have base : extendsRows f (anchors 450 50 []) := by
    intro x m
    apply rows
    simp [anchors] at m ⊢
    exact m.imp_right Or.inl
  refine ⟨⟨(BookCoercion.verified_exact ..).mpr hd,bank,⟨?_,?_⟩,h,base,admissible _ _ _ _ h base⟩,?_⟩
  · simp [BookRecourse.explains]
  · exact Nat.le_refl 420
  intro n k z rule
  cases n with
  | record r =>
    obtain ⟨m,rfl,rfl⟩ := rule
    exact congrArg Int.ofNat (rows r (by simp [anchors,m]))
  | initial =>
    obtain ⟨rfl,rfl⟩ := rule
    exact congrArg Int.ofNat (base ⟨0,0⟩ (by simp [anchors]))
  | fullPayment =>
    obtain ⟨rfl,rfl⟩ := rule
    exact congrArg Int.ofNat e
  | split =>
    obtain ⟨rfl,rfl⟩ := rule
    change 50 - (f 420 : Int) + f 420 = 50
    omega

theorem recover (a : Input) (x : Allocation) (h : realizes a x) :
    allowed x.share ∧ extendsRows x.share (anchors 450 50 a.history.rows) ∧ x = allocate x.share := by
  refine ⟨h.1.2.2.2.1,?_,?_⟩
  · intro r m
    simp only [anchors,List.mem_cons] at m
    rcases m with rfl|rfl|b
    · exact h.1.2.2.2.2.1 _ (by simp [anchors])
    · exact h.1.2.2.2.2.1 _ (by simp [anchors])
    · have e : (x.share r.reimbursed : Int) = r.attributable :=
        h.2 (.record r) _ _ ⟨b,rfl,rfl⟩
      omega
  · have e : x.delta + (x.share 420 : Int) = 50 := h.2 .split _ _ ⟨rfl,rfl⟩
    have eq : x.delta = 50 - (x.share 420 : Int) := by omega
    exact congrArg (fun d => Allocation.mk d x.share) eq

theorem checked (a : Input) (x : Allocation) (h : realizes a x) :
    BookWitness.checkCase a.reading a.history.part a.history.objected a.history.intact a.history.yes
      a.history.seq x.delta :=
  (BookWitness.bounds105 ..).mpr ((BookCoercion.verified_exact ..).mp h.1.1)

end Obligations.Audit.BookCurve
