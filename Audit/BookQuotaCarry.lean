import Audit.BookRefineIntegration
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def close (d u : Nat) : List Nat → List Nat → Prop
  | [],[] => True
  | x::xs,y::ys => y ≤ x ∧ d*y < u*x+d ∧ u*x < d*y+d ∧ close d u xs ys
  | _,_ => False

def carry (d u : Nat) : List Nat → Nat → List Nat
  | [],_ => []
  | x::xs,c => (c+u*x)/d :: carry d u xs ((c+u*x)%d)

theorem bound (d u : Nat) (xs : List Nat) (c : Nat) (h : c < d) (le : u ≤ d) :
    close d u xs (carry d u xs c) ∧
    d*total (carry d u xs c) ≤ c+u*total xs ∧
    c+u*total xs < d*total (carry d u xs c)+d := by
  induction xs generalizing c with
  | nil => simp [carry,close,total,h]
  | cons x xs ih =>
    have r := Nat.mod_lt (c+u*x) (by omega : 0 < d)
    obtain ⟨a,b,f⟩ := ih _ r
    have q := Nat.div_add_mod (c+u*x) d
    have lim : (c+u*x)/d ≤ x := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d),Nat.succ_mul,Nat.mul_comm x d]
      have := Nat.mul_le_mul_right x le
      omega
    simp only [carry,close,total,Nat.mul_add]
    exact ⟨⟨lim,by omega,by omega,a⟩,by omega,by omega⟩

theorem pinpoint (d y z : Nat) (h : d*y < d*z+d) (g : d*z < d*y+d) : y = z := by
  have step (i j : Nat) (lt : i < j) : d*i+d ≤ d*j := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  by_cases e : y < z
  · have := step y z e; omega
  by_cases f : z < y
  · have := step z y f; omega
  omega

theorem unique_rows (d u : Nat) (xs ys : List Nat) (h : close d u xs ys)
    (f : fits d u xs) : scaled d u xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨z,e⟩ := f x (.head _)
      obtain ⟨a,b,g,r⟩ := h
      rw [e] at b g
      exact ⟨a,by rw [Nat.mul_comm,pinpoint _ _ _ b g,e],ih _ r (fun j m => f _ (.tail _ m))⟩

end Obligations.Audit.BookQuota
