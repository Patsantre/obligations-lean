import Audit.BookQuotaCarry
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem endpoints (d u : Nat) (xs : List Nat) (hd : 0 < d)
    (e : carry d u xs 0 = carry d u xs (d-1)) : fits d u xs := by
  induction xs with
  | nil => simp [fits]
  | cons x xs ih =>
    rw [carry,carry] at e
    obtain ⟨a,b⟩ := List.cons.inj e
    have p := Nat.div_add_mod (0+u*x) d
    have q := Nat.div_add_mod (d-1+u*x) d
    rw [← a] at q
    have lim := Nat.mod_lt (d-1+u*x) hd
    have r : (0+u*x)%d = 0 := by omega
    have t : (d-1+u*x)%d = d-1 := by omega
    rw [r,t] at b
    intro j m
    cases m with
    | head => exact Nat.dvd_of_mod_eq_zero (by simpa using r)
    | tail _ m => exact ih b _ m

def quota (xs : List Nat) (p : Nat) (ys : List Nat) :=
  let d := total xs
  let u := min p d
  total ys = u ∧ (if d = 0 then scaled d u xs ys else close d u xs ys)

def pick (high : Bool) (xs : List Nat) (p : Nat) :=
  let d := total xs
  carry d (min p d) xs (if high then d-1 else 0)

theorem zero (xs : List Nat) (c : Nat) : scaled 0 0 xs (carry 0 0 xs c) := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih => simp [scaled,carry,ih]

theorem possible (high : Bool) (xs : List Nat) (p : Nat) : quota xs p (pick high xs p) := by
  simp only [quota,pick]
  by_cases ne : total xs = 0
  · rw [if_pos ne]
    suffices a : scaled (total xs) (min p (total xs)) xs (pick high xs p) from
      ⟨conservation _ _ _ a,a⟩
    simp [pick,ne,zero]
  rw [if_neg ne]
  let d := total xs
  let u := min p d
  let c := if high then d-1 else 0
  have hc : c < d := by dsimp only [c,d]; split <;> omega
  obtain ⟨a,b,g⟩ := bound d u xs c hc (Nat.min_le_right ..)
  change d*_ ≤ c+u*d at b
  change c+u*d < d*_+d at g
  rw [Nat.mul_comm u d] at b g
  exact ⟨pinpoint d (total (carry d u xs c)) u (by omega) (by omega),a⟩

end Obligations.Audit.BookQuota
