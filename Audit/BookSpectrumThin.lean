import Audit.BookSpectrumTable
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I K : Type} {V : K → Type}

open BookCoupled
variable (test : I → Nat → Bool)

def reject (n : Nat) : List I → Option I
  | [] => none
  | i::is => if test i n then reject n is else some i

theorem rejected (n : Nat) (is : List I) :
    match reject test n is with
    | none => ∀ i ∈ is, test i n = true
    | some j => j ∈ is ∧ test j n = false := by
  induction is with
  | nil => simp [reject]
  | cons i is ih =>
    rw [reject]
    by_cases a : test i n = true
    · rw [if_pos a]
      cases h : reject test n is <;> simp_all
    rw [if_neg a]
    simp [a]

def thin (is : List I) : List Nat → List I
  | [] => []
  | n::ns => match reject test n is with
    | none => thin is ns
    | some i => i::thin is ns

theorem sub (is : List I) (ns : List Nat) :
    (thin test is ns).length ≤ ns.length ∧ (∀ i ∈ thin test is ns, i ∈ is) ∧
    ∀ n ∈ ns, (∀ i ∈ thin test is ns, test i n = true) → ∀ i ∈ is, test i n = true := by
  induction ns with
  | nil => simp [thin]
  | cons n ns ih =>
    have g := rejected test n is
    rw [thin]
    cases h : reject test n is with
    | none =>
      rw [h] at g
      refine ⟨Nat.le.step ih.1,ih.2.1,?_⟩
      intro m b a
      cases b with
      | head => exact g
      | tail _ t => exact ih.2.2 _ t a
    | some i =>
      rw [h] at g
      refine ⟨Nat.succ_le_succ ih.1,?_,?_⟩
      · intro j b
        cases b with
        | head => exact g.1
        | tail _ t => exact ih.2.1 _ t
      intro m b a
      cases b with
      | head => exact False.elim (Bool.noConfusion (g.2.symm.trans (a i (.head _))))
      | tail _ t => exact ih.2.2 _ t (fun j f => a _ (.tail _ f))

theorem thin_exact (m : Nat) (is : List I) :
    amounts m test (thin test is (upto m)) = amounts m test is := by
  have g := sub test is (upto m)
  have point (n) (h : n ∈ upto m) :
      (thin test is (upto m)).all (fun i => test i n) = is.all (fun i => test i n) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    exact ⟨g.2.2 n h,fun a i b => a i (g.2.1 i b)⟩
  unfold amounts
  generalize eq : upto m = ns at point ⊢
  clear g eq
  -- Use a fixed predicate on both sides when descending through the candidates.
  generalize thin test is ns = js at point ⊢
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.filter,List.filter,point _ (.head _),ih (fun i b => point _ (.tail _ b))]

end Obligations.Audit.BookSpectrum
