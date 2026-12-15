import Audit.BookSharedHistoryCurve
namespace Obligations.Audit.BookSharedHistory
open BookSemantic BookUnified BookBeneficiary
variable {I : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def observations (a : Input) := anchors 450 50 a.history.rows

theorem read (a : Input) (o : Allocation) (h : realizes a o) :
    allowed o.share ∧ extendsRows o.share (observations a) := by
  refine ⟨h.1.2.2.2.1,?_⟩
  intro r hr
  rcases List.mem_cons.mp hr with e|m
  · exact h.1.2.2.2.2.1 r (by simp [anchors,e])
  rcases List.mem_cons.mp m with e|mem
  · exact h.1.2.2.2.2.1 r (by simp [anchors,e])
  have v : (o.share r.reimbursed : Int) = r.attributable :=
    h.2 (.record r) _ _ ⟨mem,rfl,rfl⟩
  omega

def unified (f : Nat → Nat) : Allocation := ⟨50 - (f contribution : Int), f⟩

theorem assemble (a : Input) (f : Nat → Nat) (mono : allowed f)
    (rows : extendsRows f (observations a)) :
    realizes a (unified f) := by
  have full : f 450 = 50 := rows ⟨450,50⟩ (by simp [observations,anchors])
  have bound : 0 ≤ 50 - (f contribution : Int) ∧ 50 - (f contribution : Int) ≤ 30 := by
    have := mono 420 450
    have := mono 450 420
    change 0 ≤ 50 - (f 420 : Int) ∧ 50 - (f 420 : Int) ≤ 30
    omega
  have bank := shares105 _ bound.1 bound.2
  have e : burden (50 - (f contribution : Int)) = f contribution := by
    unfold burden
    rw [show (50 : Int) - (50 - (f contribution : Int)) = f contribution by omega]
    simp
  rw [e] at bank
  have pair : extendsRows f (anchors 450 50 []) := by
    intro x hx
    apply rows
    simp [observations,anchors] at hx ⊢
    exact hx.imp_right Or.inl
  refine ⟨⟨(BookCoercion.verified_exact ..).mpr bound,bank,⟨?_,?_⟩,
    mono,pair,admissible _ _ _ _ mono pair⟩,?_⟩
  · simp [BookRecourse.explains]
  · exact Nat.le_refl 420
  intro n k v h
  cases n with
  | initial =>
    obtain ⟨rfl,rfl⟩ := h
    exact congrArg Int.ofNat (rows ⟨0,0⟩ (by simp [observations,anchors]))
  | fullPayment =>
    obtain ⟨rfl,rfl⟩ := h
    exact congrArg Int.ofNat full
  | record r =>
    obtain ⟨m,rfl,rfl⟩ := h
    exact congrArg Int.ofNat (rows r (by simp [observations,anchors,m]))
  | split =>
    obtain ⟨rfl,rfl⟩ := h
    change (50 - (f contribution : Int)) + f contribution = 50
    omega

theorem family (a : I → Input) (ok : ∀ i, model.admissible (a i)) :
    (∃ o, ∀ i, realizes (a i) o) ↔ coherent (fun i => observations (a i)) := by
  constructor
  · rintro ⟨o,h⟩ i j x hx y hy
    unfold fits
    rw [← (read _ o (h i)).2 x hx,← (read _ o (h j)).2 y hy]
    exact (read _ o (h i)).1 _ _
  intro c
  have cap (i : I) (x : Point) (hx : x ∈ observations (a i)) : x.attributable ≤ 50 := by
    have h := valid _ (ok i).2.2
    have m := h.2 x hx ⟨450,50⟩ (by simp [anchors])
    change x.attributable ≤ 50 + (x.reimbursed-450) at m
    by_cases v : x.reimbursed ≤ 450
    · omega
    rcases List.mem_cons.mp hx with rfl|t
    · decide
    rcases List.mem_cons.mp t with rfl|u
    · decide
    have := h.1 x u
    omega
  obtain ⟨f,mono,rows⟩ := (common _ 50 cap).mpr c
  exact ⟨unified f,fun i => assemble (a i) f mono (rows i)⟩

end Obligations.Audit.BookSharedHistory
