import Audit.BookClaimRational
namespace Obligations.Audit.BookClaimRationalOrder
open BookClaimRational BookClaimScale BookClaimMixed BookClaimMixedScale
open BookClaimChannelScale (stretch finishAt)
open BookClaimMonotone (capacity scaleCapacity below)
open BookClaimDivision (Line)
set_option maxHeartbeats 5000000

structure Trial (d : Data) where
  k : Nat
  z : Nat
  ys : List Line
  pos : 0 < k
  success : d.run k z ys

variable {d : Data}

namespace Trial
variable (t : Trial d)
def last := d.outcome t.k t.z t.ys
def closed := t.last.held.first = 0 ∧ t.last.acquired = 0
def fixed (v : Nat) := t.z = t.k*v

theorem bounds : t.k*d.low ≤ t.z ∧ t.z ≤ t.k*d.high :=
  ((d.run_iff ..).mp t.success).1

theorem buyer : t.last.acquired = t.k*d.a - t.z - t.k*capacity d.us := by
  unfold last Data.outcome
  rw [BookClaimMonotone.buyer _ _ _ ((d.run_iff ..).mp t.success).2,scaleCapacity]
  rfl

theorem paid : t.last.acquired = 0 ↔ t.k*(d.a-capacity d.us) ≤ t.z := by
  rw [buyer,Nat.mul_sub_left_distrib]
  omega

theorem compare (u : Trial d) (h : u.k*t.z ≤ t.k*u.z) :
    u.k*t.last.held.first ≤ t.k*u.last.held.first ∧
    u.k*t.last.held.second ≤ t.k*u.last.held.second ∧
    t.k*u.last.acquired ≤ u.k*t.last.acquired := by
  have a := ((d.run_iff ..).mp t.success).2
  have b := ((d.run_iff ..).mp u.success).2
  have left := BookClaimChannelScale.lift u.k _ _ _ a
  have right := BookClaimChannelScale.lift t.k _ _ _ b
  have eq : (d.us.map (magnify t.k)).map (magnify u.k) =
      (d.us.map (magnify u.k)).map (magnify t.k) := by
    rw [twice,twice,Nat.mul_comm t.k]
  have le : below (stretch u.k (d.start t.k t.z)).held (stretch t.k (d.start u.k u.z)).held := by
    simp only [below,stretch,Data.start,cut,add,BookClaimScale.scaled_final]
    simp only [scale,
      Nat.mul_sub_left_distrib,Nat.mul_add,Nat.mul_left_comm u.k t.k]
    exact ⟨by omega,by omega⟩
  have comp := BookClaimMonotone.seller _ _ _ _ _ le left (by rw [eq];exact right)
  rw [finishAt,eq,finishAt] at comp
  refine ⟨comp.1,comp.2,?_⟩
  rw [buyer,buyer]
  simp only [Nat.mul_sub_left_distrib,Nat.mul_left_comm u.k t.k]
  omega

theorem same (u : Trial d) (eq : u.k*t.z = t.k*u.z) : t.closed ↔ u.closed := by
  have a := t.compare u (Nat.le_of_eq eq)
  have b := u.compare t (Nat.le_of_eq eq.symm)
  have x := Nat.le_antisymm a.1 b.1
  have y := Nat.le_antisymm a.2.2 b.2.2
  have e : u.k*t.last.held.first = 0 ∧ u.k*t.last.acquired = 0 ↔
      t.k*u.last.held.first = 0 ∧ t.k*u.last.acquired = 0 := by rw [x,y]
  simpa [closed,Nat.mul_eq_zero,Nat.ne_of_gt t.pos,Nat.ne_of_gt u.pos] using e

end Trial

theorem obtainAt (d : Data) (x : Nat) (lo : d.low ≤ x) (hi : x ≤ d.high) :
    ∃ t : Trial d, t.fixed x := by
  obtain ⟨l,ys,p,q⟩ := d.lift 1 x (by simpa using And.intro lo hi)
  rw [Nat.mul_one] at q
  exact ⟨⟨l,l*x,ys,p,q⟩,rfl⟩

end Obligations.Audit.BookClaimRationalOrder
