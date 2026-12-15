import Audit.BookForfeitLinear
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def cutoff (a : Tariff) (c : Nat) := (c-a.fine)*10000/a.dailyBps

theorem capped (a b : Tariff) (c : Nat) (hc : a.totalCap = some c)
    (hp : 0 < a.dailyBps) (h : a.scaledAt 0 ≤ b.scaledAt 0)
    (k : a.scaledAt (cutoff a c) ≤ b.scaledAt (cutoff a c))
    (l : a.scaledAt (cutoff a c+1) ≤ b.scaledAt (cutoff a c+1))
    (x : Nat) : a.scaledAt x ≤ b.scaledAt x := by
  have formula (z : Nat) : a.scaledAt z = min (line a z) (c*10000) := by
    simp [Tariff.scaledAt,hc,line]
  rw [formula] at h k l ⊢
  let n := cutoff a c
  by_cases e : c ≤ a.fine
  · have := mono b (Nat.zero_le x)
    simp [line] at h
    omega
  by_cases hx : x ≤ n
  · have bound : n * a.dailyBps ≤ (c-a.fine)*10000 := Nat.div_mul_le_self _ _
    have f : line a n ≤ c * 10000 := by unfold line; omega
    have g : line a 0 ≤ c * 10000 := by simp [line]; omega
    rw [Nat.min_eq_left g] at h
    rw [Nat.min_eq_left f] at k
    exact Nat.le_trans (Nat.min_le_left _ _) (segment a b n x hx h k)
  have past : (c-a.fine)*10000 < (n+1)*a.dailyBps :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have high : c*10000 ≤ line a (n+1) := by unfold line; omega
  rw [Nat.min_eq_right high] at l
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans l (mono b (by omega)))

theorem all_bases (a b : Tariff) :
    a.boundedBy b = true ↔ ∀ x, a.scaledAt x ≤ b.scaledAt x := by
  by_cases z : a.dailyBps = 0
  · simp [Tariff.boundedBy,z]
    constructor
    · intro h n
      have eq : a.scaledAt n = a.scaledAt 0 := by simp [Tariff.scaledAt,z]
      exact eq ▸ Nat.le_trans h (mono b (Nat.zero_le n))
    exact fun h => h 0
  have hp := Nat.pos_of_ne_zero z
  cases hc : a.totalCap with
  | none =>
    simp [Tariff.boundedBy,z,hc]
    have bn : b.totalCap.isNone = true ↔ b.totalCap = none := by cases b.totalCap <;> simp
    rw [bn]
    constructor
    · rintro ⟨h,hb,k⟩ x
      simp [Tariff.scaledAt,hc,hb] at h ⊢
      exact intercept a b (by omega) k x
    exact fun h => ⟨h 0,unlimited a b hc hp h⟩
  | some c =>
    simp [Tariff.boundedBy,z,hc]
    exact ⟨fun ⟨h,k,l⟩ => capped a b c hc hp h k l, fun h => ⟨h _,h _,h _⟩⟩

end Obligations.Audit.BookForfeit
