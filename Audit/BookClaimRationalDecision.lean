import Audit.BookClaimRationalOrder
namespace Obligations.Audit.BookClaimRationalDecision
open BookClaimRational BookClaimRationalOrder
open BookClaimMonotone (capacity)
set_option maxHeartbeats 5000000

def need (d : Data) := d.a-capacity d.us
def test (d : Data) := min d.high (max d.low (need d))

variable {d : Data} (l m h : Trial d)

theorem low (a : l.fixed d.low) (t : Trial d) : t.k*l.z ≤ l.k*t.z := by
  rw [show l.z = _ from a,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ t.bounds.1

theorem high (b : h.fixed d.high) (t : Trial d) : h.k*t.z ≤ t.k*h.z := by
  rw [show h.z = _ from b,Nat.mul_left_comm t.k h.k]
  exact Nat.mul_le_mul_left _ t.bounds.2

theorem any (p : m.fixed (test d)) : (∃ t : Trial d, t.closed) ↔ m.closed := by
  constructor
  · rintro ⟨t,s,u⟩
    have paid : t.k*need d ≤ t.z := t.paid.mp u
    have cap : need d ≤ d.high := Nat.le_of_mul_le_mul_left (Nat.le_trans paid t.bounds.2) t.pos
    have e : m.z = m.k*test d := p
    have bound : t.k*m.z ≤ m.k*t.z := by
      rw [e,Nat.mul_left_comm]
      apply Nat.mul_le_mul_left
      unfold test
      rw [←Nat.mul_min_mul_left,←Nat.mul_max_mul_left]
      have := t.bounds.1
      omega
    have eq := (m.compare t bound).1
    rw [s,Nat.mul_zero] at eq
    refine ⟨?_,m.paid.mpr ?_⟩
    · exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
        (show t.k*m.last.held.first ≤ t.k*0 by simpa using eq) t.pos)
    rw [e]
    exact Nat.mul_le_mul_left _ (show need d ≤ test d by unfold test;omega)
  exact fun q => ⟨m,q⟩

theorem every (a : l.fixed d.low) (b : h.fixed d.high) :
    (∀ t : Trial d, t.closed) ↔ l.closed ∧ h.closed := by
  constructor
  · exact fun all => ⟨all l,all h⟩
  rintro ⟨x,y⟩ t
  have first := (t.compare h (high h b t)).1
  have second := (l.compare t (low l a t)).2.2
  rw [y.1,Nat.mul_zero] at first
  rw [x.2,Nat.mul_zero] at second
  exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
    (show h.k*t.last.held.first ≤ h.k*0 by simpa using first) h.pos),
    Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
    (show l.k*t.last.acquired ≤ l.k*0 by simpa using second) l.pos)⟩

theorem decidableAt (d : Data) :
    ∃ l m h : Trial d, l.fixed d.low ∧ m.fixed (test d) ∧ h.fixed d.high ∧
      ((∀ t : Trial d, t.closed) ↔ l.closed ∧ h.closed) ∧
      ((∃ t : Trial d, t.closed) ↔ m.closed) := by
  have le := d.ordered
  obtain ⟨l,a⟩ := obtainAt d d.low (Nat.le_refl _) le
  obtain ⟨h,b⟩ := obtainAt d d.high le (Nat.le_refl _)
  obtain ⟨m,c⟩ := obtainAt d (test d) (by unfold test;omega) (by unfold test;omega)
  exact ⟨l,m,h,a,c,b,every l h a b,any m c⟩

end Obligations.Audit.BookClaimRationalDecision
