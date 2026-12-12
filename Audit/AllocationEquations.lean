import Audit.AllocationGroups

/- Выбор достаточного числа контрольных равенств над целыми числами.
Деления нет, планы по-прежнему принимают натуральные значения. -/
namespace Obligations.Audit.AllocationEquations
open AllocationGroups ReturnCapacity
variable {I K : Type}

abbrev Form (I : Type) := (I → Nat) → Int

def Affine : List I → Form I → Prop
  | [],f => ∃ c, ∀ x, f x = c
  | i :: is,f => ∃ (c : Int) (g : Form I), Affine is g ∧ ∀ x, f x = c * (x i : Int) + g x

theorem constant (ids : List I) (c : Int) : Affine ids (fun _ => c) := by
  induction ids with
  | nil => exact ⟨c,fun _ => rfl⟩
  | cons i is ih => exact ⟨0,_,ih,by simp⟩

theorem coordinate (ids : List I) (j : I) (m : j ∈ ids) :
    Affine ids (fun x => (x j : Int)) := by
  induction ids with
  | nil => contradiction
  | cons i is ih =>
    rcases List.mem_cons.mp m with rfl | k
    · exact ⟨1,_,constant is 0,by simp⟩
    · exact ⟨0,_,ih k,by simp⟩

theorem combine (ids : List I) (f g : Form I) (hf : Affine ids f) (hg : Affine ids g)
    (u v : Int) : Affine ids (fun x => u * f x + v * g x) := by
  induction ids generalizing f g with
  | nil =>
    obtain ⟨a,h⟩ := hf
    obtain ⟨b,k⟩ := hg
    exact ⟨u*a+v*b,fun x => by dsimp only; rw [h,k]⟩
  | cons i is ih =>
    obtain ⟨a,p,h,e⟩ := hf
    obtain ⟨b,q,k,t⟩ := hg
    refine ⟨u*a+v*b,_,ih p q h k,?_⟩
    intro x
    dsimp only
    rw [e,t,Int.mul_add,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
    omega

theorem equation (ids is : List I) (inside : ∀ i ∈ is, i ∈ ids) (n : Nat) :
    Affine ids (fun x => (sum x is : Int) - (n : Int)) := by
  induction is with
  | nil => exact constant ids (0 - (n : Int))
  | cons i is ih =>
    have t := combine ids _ _ (coordinate ids i (inside i (.head _)))
      (ih (fun j m => inside j (.tail _ m))) 1 1
    simp only [Int.one_mul] at t
    rw [show (fun x : I → Nat => (sum x (i :: is) : Int) - (n : Int)) =
      (fun x => (x i : Int) + ((sum x is : Int) - (n : Int))) by
        funext x; rw [sum,Int.ofNat_add]; omega]
    exact t

theorem basis (ids : List I) (f : K → Form I) (ok : ∀ j, Affine ids (f j)) :
    ∃ ks : List K, ks.length ≤ ids.length + 1 ∧
      ∀ x, (∀ j ∈ ks, f j x = 0) → ∀ j, f j x = 0 := by
  induction ids generalizing f with
  | nil =>
    by_cases h : ∃ j x, f j x ≠ 0
    · obtain ⟨j,y,ne⟩ := h
      obtain ⟨c,e⟩ := ok j
      refine ⟨[j],by simp,?_⟩
      intro x t
      exact False.elim (ne ((e y).trans ((e x).symm.trans (t j (.head _)))))
    · exact ⟨[],by simp,fun x _ j => Classical.byContradiction fun n => h ⟨j,x,n⟩⟩
  | cons i is ih =>
    simp only [Affine] at ok
    let a := fun j => (ok j).choose
    let g := fun j => (ok j).choose_spec.choose
    have hg (j) : Affine is (g j) := (ok j).choose_spec.choose_spec.1
    have e (j x) : f j x = a j * (x i : Int) + g j x := (ok j).choose_spec.choose_spec.2 x
    by_cases h : ∃ j, a j ≠ 0
    · obtain ⟨p,ne⟩ := h
      let r := fun j x => a p * g j x + (-a j) * g p x
      obtain ⟨ks,len,all⟩ := ih r (fun j => combine is _ _ (hg j) (hg p) _ _)
      refine ⟨p::ks,by simp only [List.length_cons]; omega,?_⟩
      intro x t j
      have rel (k) : r k x = a p * f k x := by
        have z := t p (.head _)
        rw [e] at z
        have u : g p x = -(a p * (x i : Int)) := by omega
        dsimp only [r]
        rw [e,u,Int.neg_mul_neg,Int.mul_add,Int.mul_left_comm (a k)]
        omega
      have zero := all x (fun k m => by rw [rel,t k (.tail _ m),Int.mul_zero]) j
      rw [rel] at zero
      exact (Int.mul_eq_zero.mp zero).resolve_left ne
    · have eq (j x) : f j x = g j x := by
        have z : a j = 0 := Classical.byContradiction fun n => h ⟨j,n⟩
        rw [e,z,Int.zero_mul,Int.zero_add]
      obtain ⟨ks,len,all⟩ := ih g hg
      exact ⟨ks,by simp only [List.length_cons]; omega,fun x t j =>
        (eq j x).trans (all x (fun k m => (eq k x).symm.trans (t k m)) j)⟩

theorem reduce (ids : List I) (gs : K → Group I)
    (inside : ∀ k i, i ∈ (gs k).1 → i ∈ ids) :
    ∃ ks : List K, ks.length ≤ ids.length + 1 ∧
      ∀ x, (∀ k ∈ ks, sum x (gs k).1 = (gs k).2) → ∀ k, sum x (gs k).1 = (gs k).2 := by
  obtain ⟨ks,len,all⟩ := basis ids _ (fun k => equation ids _ (inside k) (gs k).2)
  refine ⟨ks,len,?_⟩
  intro x h k
  have eq := all x (fun j m => by simp [h j m]) k
  omega

end Obligations.Audit.AllocationEquations
