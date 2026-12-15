import Audit.BookReconcileCandidates
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def rows (f : String → List Nat) : List String → List Amounts
  | [] => [fun _ => 0]
  | i::ks => (f i).bind fun n => (rows f ks).map fun x j => if j = i then n else x j

theorem outside_rows (f : String → List Nat) (ks : List String) (x : Amounts)
    (m : x ∈ rows f ks) (i : String) (h : i ∉ ks) : x i = 0 := by
  induction ks generalizing x with
  | nil => simp [rows] at m; rw [m]
  | cons j ks ih =>
    rw [rows,BookRefund.bind_mem] at m
    obtain ⟨n,_,a⟩ := m
    obtain ⟨y,b,rfl⟩ := List.mem_map.mp a
    simp at h
    simp [h.1,ih _ b h.2]

theorem in_rows (f : String → List Nat) (ks : List String) (x : Amounts)
    (ok : distinct ks) (a : ∀ i ∈ ks, x i ∈ f i) (z : ∀ i, i ∉ ks → x i = 0) :
    x ∈ rows f ks := by
  induction ks generalizing x with
  | nil =>
    simp only [rows]
    have eq : x = fun _ => 0 := funext fun i => z _ (by simp)
    rw [eq]; exact List.Mem.head _
  | cons j ks ih =>
    let y : Amounts := fun i => if i = j then 0 else x i
    rw [rows,BookRefund.bind_mem]
    refine ⟨x j,a j (.head _),List.mem_map.mpr ⟨y,ih y ok.2 ?_ ?_,?_⟩⟩
    · intro i m
      have ne : i ≠ j := by intro e; subst i; exact ok.1 m
      simpa [y,ne] using a i (.tail _ m)
    · intro i m
      dsimp only [y]
      split
      · rfl
      rename_i ne
      exact z _ (by simp [ne,m])
    funext i
    by_cases e : i = j <;> simp [e,y]

def test (d u : Nat) : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => decide (y ≤ x) &&
    (if d = 0 then decide (y*d = u*x) else decide (d*y < u*x+d ∧ u*x < d*y+d)) &&
    test d u xs ys
  | _,_ => false

theorem row_exact (d u : Nat) (xs ys : List Nat) : test d u xs ys = true ↔
    (if d = 0 then scaled d u xs ys else close d u xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> split <;> simp [test,scaled,close]
  | cons i xs ih =>
    cases ys <;> by_cases e : d = 0 <;> simp only [test,Bool.and_eq_true,ih]; all_goals simp [e,scaled,close,and_assoc]

def check : Tiers → Nat → Tiers → Bool
  | [],_,[] => true
  | g::gs,p,r::rs =>
    let d := total g
    decide (total r = min p d) && test d (min p d) g r && check gs (p-d) rs
  | _,_,_ => false

theorem check_exact (gs : Tiers) (p : Nat) (rs : Tiers) : check gs p rs = true ↔ accepts gs p rs := by
  induction gs generalizing p rs with
  | nil => cases rs <;> simp [check,accepts]
  | cons g gs ih => cases rs <;> simp [check,accepts,quota,row_exact,ih]

end Obligations.Audit.BookReconcile
