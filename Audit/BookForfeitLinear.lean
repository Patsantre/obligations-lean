import Audit.BookForfeitTests
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def line (a : Tariff) (n : Nat) := a.fine * 10000 + n * a.dailyBps

theorem mono (t : Tariff) {x y : Nat} (h : x ≤ y) : t.scaledAt x ≤ t.scaledAt y := by
  have := Nat.mul_le_mul_right t.dailyBps h
  unfold Tariff.scaledAt
  cases t.totalCap <;> simp only [Option.elim] <;> omega

theorem intercept (a b : Tariff) (h : a.fine ≤ b.fine) (k : a.dailyBps ≤ b.dailyBps)
    (n : Nat) : line a n ≤ line b n := by
  have := Nat.mul_le_mul_left n k
  unfold line
  omega

theorem segment (a b : Tariff) (n x : Nat) (hx : x ≤ n)
    (h : line a 0 ≤ b.scaledAt 0) (k : line a n ≤ b.scaledAt n) :
    line a x ≤ b.scaledAt x := by
  have ha : line a 0 ≤ line b 0 ∧ line a n ≤ line b n := by
    unfold Tariff.scaledAt at h k
    unfold line at *
    cases e : b.totalCap <;> simp only [e,Option.elim] at * <;> omega
  have mid : line a x ≤ line b x := by
    by_cases e : a.dailyBps ≤ b.dailyBps
    · exact intercept a b (by have hh := ha.1; simp [line] at hh; omega) e x
    have le := Nat.mul_le_mul_left (n-x) (Nat.le_of_not_le e)
    have mul (r : Nat) : n*r = x*r + (n-x)*r := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hx]
    have ma := mul a.dailyBps
    have mb := mul b.dailyBps
    unfold line at *
    omega
  have upper := Nat.mul_le_mul_right a.dailyBps hx
  unfold Tariff.scaledAt at k ⊢
  unfold line at *
  cases e : b.totalCap <;> simp only [e,Option.elim] at * <;> omega

theorem unlimited (a b : Tariff) (ha : a.totalCap = none) (hp : 0 < a.dailyBps)
    (h : ∀ n, a.scaledAt n ≤ b.scaledAt n) :
    b.totalCap = none ∧ a.dailyBps ≤ b.dailyBps := by
  have hb : b.totalCap = none := by
    cases e : b.totalCap with
    | none => rfl
    | some c =>
      specialize h (c*10000+1)
      have := Nat.mul_le_mul_left (c*10000+1) hp
      simp [Tariff.scaledAt,ha,e] at h
      omega
  refine ⟨hb,?_⟩
  apply Nat.le_of_not_lt
  intro lt
  let n := b.fine * 10000 + 1
  specialize h n
  have grow := Nat.mul_le_mul_left n lt
  change n * (b.dailyBps + 1) ≤ _ at grow
  rw [Nat.mul_add,Nat.mul_one] at grow
  simp only [Tariff.scaledAt,ha,hb,Option.elim] at h
  omega

end Obligations.Audit.BookForfeit
