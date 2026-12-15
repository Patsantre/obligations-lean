import Audit.BookDefenceTests
import Audit.RecourseLossBalance
namespace Obligations.Audit.BookLossShare
open PluralObligation Recourse
open BookMatrix (drop fill erase plus minus fill_spec single point le_total)
variable {n face : Nat}

variable (f : Fin n) (loss : Nat)

def spread (f : Fin n) (k : Nat) := drop (fun _ => k) f

theorem total (k : Nat) : sumMembers n (spread f k) = (n-1)*k := by
  have h := erase (fun _ => k) f
  rw [sumConstant] at h
  have t := f.isLt
  have e : n = n-1+1 := by omega
  have q : n*k = (n-1)*k + k := by
    conv => lhs; lhs; rw [e]
    rw [Nat.succ_mul]
  unfold spread
  omega

def bonus (b : Fin n → Nat) :=
  (∀ i, b i ≤ spread f 1 i) ∧ sumMembers n b = loss % (n-1)

def extra (b : Fin n → Nat) (i : Fin n) := spread f (loss / (n-1)) i + b i

theorem extra_total (b : Fin n → Nat) (h : bonus f loss b) :
    sumMembers n (extra f loss b) = loss := by
  unfold extra
  rw [plus,total,h.2,Nat.add_comm,Nat.mod_add_div]

theorem exists_bonus (many : 2 ≤ n) : ∃ b, bonus f loss b := by
  obtain ⟨le,t⟩ := fill_spec (spread f 1) (loss % (n-1))
  rw [total,Nat.mul_one,Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt loss (by omega)))] at t
  exact ⟨_,le,t⟩

theorem bonus_at (i : Fin n) (other : i ≠ f) (z : Nat) :
    (∃ b, bonus f loss b ∧ b i = z) ↔ z ≤ 1 ∧ z ≤ loss % (n-1) := by
  have cap : spread f 1 i = 1 := by simp [spread,drop,other]
  constructor
  · rintro ⟨b,⟨bound,t⟩,rfl⟩
    exact ⟨cap ▸ bound i,t ▸ le_total b i⟩
  rintro ⟨a,c⟩
  let r := loss % (n-1)
  let x := spread f 1
  let y := drop x i
  have room : r-z ≤ sumMembers n y := by
    have e := erase x i
    have u : sumMembers n x = n-1 := by simp [x,total]
    have v : x i = 1 := cap
    have t : r < n-1 := Nat.mod_lt _ (by omega)
    change r-z ≤ sumMembers n (drop x i)
    omega
  let w := fill n y (r-z)
  obtain ⟨bound,t⟩ := fill_spec y (r-z)
  rw [Nat.min_eq_left room] at t
  have wi : w i = 0 := Nat.eq_zero_of_le_zero (by simpa [y,drop,w] using bound i)
  refine ⟨fun j => w j + single i z j,⟨?_,?_⟩,by simp [wi,single]⟩
  · intro j
    by_cases h : j = i
    · simpa [h,wi,single,cap] using a
    simpa [w,y,drop,single,h,x] using bound j
  rw [plus,point]
  change sumMembers n w = r-z at t
  change sumMembers n w + z = r
  change z ≤ r at c
  omega

end Obligations.Audit.BookLossShare
