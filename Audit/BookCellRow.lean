import Audit.BookApportionOptions
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion

abbrev Policy := String → String → Nat → Bool
abbrev Rules := String → Policy

def set (j : String) (n : Nat) (x : Amounts) : Amounts :=
  fun k => if k = j then n else x k

def range (lo hi : Nat) := (upto (hi-lo)).map (fun i => lo + i) |>.filter (fun n => decide (n ≤ hi))

theorem range_exact (lo hi n : Nat) : n ∈ range lo hi ↔ lo ≤ n ∧ n ≤ hi := by
  simp only [range,List.mem_filter,List.mem_map,upto_exact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,_,e⟩,h⟩; omega
  intro h
  exact ⟨⟨n-lo,by omega,by omega⟩,h.2⟩

def row (c : Amounts) (a : String → Nat → Bool) :
    List String → Nat → (Amounts → Bool) → Bool
  | [],t,k => decide (t = 0) && k (fun _ => 0)
  | j::js,t,k =>
    (range (t - sum c js) (min t (c j))).any fun n =>
      a j n && row c a js (t-n) (fun x => k (set j n x))

def legal (c : Amounts) (a : String → Nat → Bool) (js : List String) (t : Nat) (x : Amounts) :=
  sum x js = t ∧ ∀ j ∈ js, x j ≤ c j ∧ a j (x j) = true

theorem set_rest (j : String) (js : List String) (h : j ∉ js) (n : Nat) (x : Amounts) :
    sum (set j n x) js = sum x js :=
  same _ _ _ (fun i m => if_neg (by rintro rfl; exact h m))

theorem row_exact (c : Amounts) (a : String → Nat → Bool) (js : List String)
    (hd : distinct js) (t : Nat) (k : Amounts → Bool)
    (ext : ∀ x y, (∀ j ∈ js, x j = y j) → k x = k y) :
    row c a js t k = true ↔ ∃ x, legal c a js t x ∧ k x = true := by
  induction js generalizing t k with
  | nil =>
    simp only [row,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨rfl,h⟩; exact ⟨_,⟨rfl,by simp⟩,h⟩
    rintro ⟨x,⟨e,_⟩,h⟩
    exact ⟨e.symm,(ext _ x (by simp)).trans h⟩
  | cons j js ih =>
    have step (n) := ih hd.2 (t-n) (fun x => k (set j n x)) (by
      intro x y e
      apply ext
      intro i m
      cases m with
      | head => simp [set]
      | tail _ u => simp [set,e i u])
    simp only [row,List.any_eq_true,range_exact,Bool.and_eq_true,step]
    constructor
    · rintro ⟨n,⟨_,le⟩,ok,x,⟨s,b⟩,yes⟩
      refine ⟨set j n x,⟨?_,?_⟩,yes⟩
      · rw [sum,set_rest _ _ hd.1]
        simp only [set,if_true]
        omega
      intro i m
      cases m with
      | head => simp [set,ok]; omega
      | tail _ u =>
        have ne : i ≠ j := by rintro rfl; exact hd.1 u
        simpa [set,ne] using b i u
    rintro ⟨x,⟨s,b⟩,yes⟩
    rw [sum] at s
    have z := b j (.head _)
    have q := delta js x c (fun i m => (b i (.tail _ m)).1)
    refine ⟨x j,⟨by omega,by omega⟩,z.2,x,⟨by omega,fun i m => b i (.tail _ m)⟩,?_⟩
    exact (ext _ x (by intro i _; unfold set; split <;> simp_all)).trans yes

end Obligations.Audit.BookCell
