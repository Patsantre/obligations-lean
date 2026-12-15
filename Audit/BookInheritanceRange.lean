import Audit.BookPledgedTests
import Obligations.StatutoryDebtAccount
import Audit.SoleHeirIdentity
namespace Obligations.Audit.BookInheritance
open StatutoryDebt

structure Row where
  balance : Nat
  usedMin : Nat
  usedMax : Nat
  award : Nat

def matchesRow (who : P) (r : Row) (cap : Nat) :=
  ∃ u, r.usedMin ≤ u ∧ u ≤ r.usedMax ∧
    (Holder.mk who (.estate (some cap))).amount r.balance u = .ok r.award

def fits (r : Row) (cap : Nat) :=
  r.usedMin ≤ r.usedMax ∧ r.award ≤ r.balance ∧ r.usedMin+r.award ≤ cap ∧
    (r.award = r.balance ∨ cap ≤ r.usedMax+r.award)

theorem exact (who : P) (r : Row) (cap : Nat) : matchesRow who r cap ↔ fits r cap := by
  unfold matchesRow fits
  simp only [Holder.amount,Surety.Heir.available]
  constructor
  · rintro ⟨u,l,h,s⟩
    split at s
    · contradiction
    simp at s
    omega
  intro h
  refine ⟨min r.usedMax (cap-r.award),by omega,by omega,?_⟩
  split
  · omega
  simp; omega

def lower : List Row → Nat
  | [] => 0
  | r::xs => max (r.usedMin+r.award) (lower xs)

def common (who : P) (xs : List Row) (cap : Nat) := ∀ r ∈ xs, matchesRow who r cap

theorem bound (who : P) (xs : List Row) (n : Nat) (h : common who xs n) :
    lower xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have := ((exact ..).mp (h r (by simp))).2.2.1
    have := ih (fun y m => h y (by simp [m]))
    rw [lower]; omega

theorem least (who : P) (xs : List Row) :
    (∃ n, common who xs n) ↔ common who xs (lower xs) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨n,h⟩ r m
  have a := (exact ..).mp (h r m)
  have b := bound who xs n h
  have l : r.usedMin+r.award ≤ lower xs := by
    clear h a b
    induction xs with
    | nil => cases m
    | cons x ys ih =>
      rw [lower]
      rcases List.mem_cons.mp m with e|z
      · subst x; omega
      have := ih z
      omega
  rw [exact]
  unfold fits at *
  omega

end Obligations.Audit.BookInheritance
