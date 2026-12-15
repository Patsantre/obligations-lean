import Audit.BookQuotaIntegration
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def near (d n : Nat) :=
  if d ∣ n then [n/d] else [n/d,n/d+1]

theorem neighbor (d n y : Nat) (pos : 0 < d) (a : d*y < n+d) (b : n < d*y+d) :
    y ∈ near d n := by
  have q := Nat.div_add_mod n d
  have r := Nat.mod_lt n pos
  have step (i j : Nat) (lt : i < j) : d*i+d ≤ d*j := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ lt
  have lo : n/d ≤ y := by
    apply Nat.le_of_not_lt
    intro h
    have := step y (n/d) (by omega)
    omega
  unfold near
  split
  · rename_i h
    have := Nat.mod_eq_zero_of_dvd h
    simp
    exact (pinpoint d y (n/d) (by omega) (by omega))
  have hi : y ≤ n/d+1 := by
    apply Nat.le_of_not_lt
    intro h
    have t := step (n/d+1) y (by omega)
    rw [Nat.mul_succ] at t
    omega
  simp; omega

def candidates (b : Amounts) : Groups → Nat → String → List Nat
  | [],_,_ => [0]
  | g::gs,p,i =>
    let d := total (g.map b)
    if i ∈ g then near d (min p d*b i) else candidates b gs (p-d) i

theorem included (b x : Amounts) (gs : Groups) (p : Nat)
    (a : accepts (view b gs) p (view x gs)) (i : String) (m : i ∈ keys gs) :
    x i ∈ candidates b gs p i := by
  induction gs generalizing p with
  | nil => cases m
  | cons g gs ih =>
    simp only [candidates]
    by_cases h : i ∈ g
    · rw [if_pos h]
      have f := a.1.2
      have eq := a.1.1
      clear a ih m
      generalize total (g.map b) = d at f eq ⊢
      split at f
      · rename_i z
        simp [z,near] at eq ⊢
        clear f
        induction g with
        | nil => cases h
        | cons j g step =>
          simp only [List.map_cons,total] at eq
          cases h with
          | head => omega
          | tail _ mem => exact step mem (by omega)
      rename_i ne
      clear eq
      induction g with
      | nil => cases h
      | cons j g step =>
        cases h with
        | head => exact neighbor _ _ _ (by omega) f.2.1 f.2.2.1
        | tail _ mem => exact step mem f.2.2.2
    rw [if_neg h]
    exact ih _ a.2 ((ChoiceLossBook.mem_append ..).mp m |>.resolve_left h)

end Obligations.Audit.BookReconcile
