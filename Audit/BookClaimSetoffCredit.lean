import Audit.BookClaimSetoff
namespace Obligations.Audit.BookClaimSetoffCredit
open BookClaimRational BookClaimRationalOrder BookClaimRationalDecision
open BookClaimSetoff
open BookClaimMonotone (capacity)
open AssignedSetoff (Reading)
set_option maxHeartbeats 5000000

variable {d : Data} (t : Trial d) (available cap : Nat)
def credit := (BookOffset.posting (t.k*available) t.last.acquired (t.k*cap)).units

def allowable (u : Nat) :=
  u ≤ t.k*available ∧ u ≤ t.last.acquired ∧ u ≤ t.k*cap ∧
    (u = t.k*available ∨ u = t.last.acquired ∨ u = t.k*cap)

theorem maximal (u : Nat) : allowable t available cap u ↔ u = credit t available cap :=
  (BookOffset.maximal ..).symm

def rest := t.last.acquired - credit t available cap
def closed := t.last.held.first = 0 ∧ rest t available cap = 0

theorem balance :
    rest t available cap + credit t available cap = t.last.acquired ∧
    (t.k*available-credit t available cap) + credit t available cap = t.k*available ∧
    credit t available cap ≤ t.k*cap := by
  obtain ⟨a,b,c,_⟩ := (maximal t available cap _).mpr rfl
  exact ⟨Nat.sub_add_cancel b,Nat.sub_add_cancel a,c⟩

def threshold (d : Data) := need d - min available cap

theorem extinction :
    rest t available cap = 0 ↔ t.k * threshold available cap d ≤ t.z := by
  unfold rest credit threshold need
  rw [t.buyer,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,←Nat.mul_min_mul_left]
  simp only [BookOffset.posting]
  omega

def test (d : Data) := min d.high (max d.low (threshold available cap d))

theorem possible (m : Trial d) (p : m.fixed (test available cap d)) :
    (∃ t : Trial d, closed t available cap) ↔ closed m available cap := by
  constructor
  · rintro ⟨t,s,u⟩
    have paid := (extinction ..).mp u
    have lim := Nat.le_of_mul_le_mul_left (Nat.le_trans paid t.bounds.2) t.pos
    have e : m.z = m.k*test available cap d := p
    have bound : t.k*m.z ≤ m.k*t.z := by
      rw [e,Nat.mul_left_comm]
      apply Nat.mul_le_mul_left
      unfold test
      rw [←Nat.mul_min_mul_left,←Nat.mul_max_mul_left]
      have := t.bounds.1
      omega
    have eq := (m.compare t bound).1
    rw [s,Nat.mul_zero] at eq
    refine ⟨Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
      (show t.k*m.last.held.first ≤ t.k*0 by simpa using eq) t.pos),(extinction ..).mpr ?_⟩
    rw [e]
    exact Nat.mul_le_mul_left _ (show threshold available cap d ≤ test available cap d by unfold test;omega)
  exact fun q => ⟨m,q⟩

theorem necessary (l h : Trial d) (a : l.fixed d.low) (b : h.fixed d.high) :
    (∀ t : Trial d, closed t available cap) ↔ closed l available cap ∧ closed h available cap := by
  constructor
  · exact fun all => ⟨all l,all h⟩
  rintro ⟨x,y⟩ t
  have first := (t.compare h (high h b t)).1
  rw [y.1,Nat.mul_zero] at first
  have q := (extinction ..).mp x.2
  rw [show l.z = _ from a] at q
  have e := Nat.le_of_mul_le_mul_left q l.pos
  exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left
    (show h.k*t.last.held.first ≤ h.k*0 by simpa using first) h.pos),
    (extinction ..).mpr (Nat.le_trans (Nat.mul_le_mul_left _ e) t.bounds.1)⟩

end Obligations.Audit.BookClaimSetoffCredit
