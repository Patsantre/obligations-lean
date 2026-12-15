import Audit.BookPayersSplit
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

def possible (is : List K) (c : K → Nat) (p s : Nat) (i : K) (x y : Nat) :=
  ∃ a b, fits is c p s a b ∧ a i = x ∧ b i = y

def bounds (total here p s x y : Nat) :=
  x ≤ p ∧ y ≤ s ∧ x + y ≤ here ∧ (p-x) + (s-y) ≤ total - here

theorem insert (is : List K) (i : K) (m : i ∈ is) (d : distinct is)
    (a : K → Nat) (p x : Nat) (le : x ≤ p) (h : part is (p-x) a) :
    part is p (fun k => a k + point i x k) := by
  constructor
  · rw [add,h.1,CapitalReview.spike is d i m (point i x) (fun k ne => if_neg (Ne.symm ne))]
    simp [point,Nat.sub_add_cancel le]
  intro k mk
  have ne : k ≠ i := fun e => mk (e.symm ▸ m)
  simp [point,h.2 k mk,ne]

theorem range_iff (is : List K) (c : K → Nat) (i : K) (d : distinct is) (m : i ∈ is)
    (p s x y : Nat) :
    possible is c p s i x y ↔ bounds (sum c is) (c i) p s x y := by
  have cap := apart is i d m c
  constructor
  · rintro ⟨a,b,⟨⟨ha,_⟩,⟨hb,_⟩,le⟩,rfl,rfl⟩
    have left := apart is i d m a
    have right := apart is i d m b
    have rest : sum (off i a) is + sum (off i b) is ≤ sum (off i c) is := by
      rw [←add]
      apply sum_le
      intro k _
      by_cases e : k = i
      · simp [off,e]
      simpa [off,e] using le k
    exact ⟨by omega,by omega,le i,by omega⟩
  rintro ⟨hx,hy,l,r⟩
  obtain ⟨a,b,ha,hb,h⟩ := (feasible is (off i c) (p-x) (s-y) d).mpr (by omega)
  have z := h i
  simp [off] at z
  have za : a i = 0 := by omega
  have zb : b i = 0 := by omega
  refine ⟨_,_,⟨insert is i m d a p x hx ha,insert is i m d b s y hy hb,?_⟩,
    by simp [point,za,zb],by simp [point,za,zb]⟩
  intro k
  by_cases e : k = i
  · simpa [e,za,zb,point] using l
  simpa [off,point,e] using h k

end Obligations.Audit.BookPayers
