import Audit.BookQuotaBalance
namespace Obligations.Audit.BookQuota
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem equal_treatment (x p : Nat) :
    (∃ y, quota [x,x] p [y,y]) ↔ 2 ∣ min p (x+x) := by
  constructor
  · rintro ⟨y,h⟩
    have a := h.1
    simp only [total,Nat.add_zero] at a
    exact ⟨y,by omega⟩
  rintro ⟨y,e⟩
  have le : y ≤ x := by omega
  have eq : (x+x)*y = min p (x+x)*x := by
    rw [e,Nat.add_mul,Nat.mul_comm x y,← Nat.add_mul,← Nat.two_mul]
  refine ⟨y,?_⟩
  simp only [quota,total,Nat.add_zero]
  refine ⟨by omega,?_⟩
  split
  · simp [scaled,le,Nat.mul_comm y (x+x),eq]
  rename_i ne
  simp only [close]
  exact ⟨le,by omega,by omega,le,by omega,by omega,trivial⟩

theorem symmetry_gap (x p : Nat) (room : p ≤ x+x) (odd : ¬ 2 ∣ p) :
    (∃ a b, quota [x,x] p [a,b] ∧ quota [x,x] p [b,a] ∧ a ≠ b) ∧
    ¬ ∃ y, quota [x,x] p [y,y] := by
  have no : ¬ ∃ y, quota [x,x] p [y,y] := by
    rw [equal_treatment,Nat.min_eq_left room]
    exact odd
  have swap (a b : Nat) (h : quota [x,x] p [a,b]) :
      ∃ i j, quota [x,x] p [i,j] ∧ quota [x,x] p [j,i] ∧ i ≠ j := by
    refine ⟨a,b,h,?_,fun e => no ⟨a,by rwa [← e] at h⟩⟩
    simp only [quota,total,Nat.add_zero,scaled,close] at h ⊢
    rw [Nat.add_comm b a]
    split at h <;> rename_i g
    · rw [if_pos g]; exact ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.1,h.2.2.1,trivial⟩
    rw [if_neg g]
    obtain ⟨z,a,b,c,d,e,f,_⟩ := h
    exact ⟨z,d,e,f,a,b,c,trivial⟩
  exact ⟨swap _ _ (possible false [x,x] p),no⟩

end Obligations.Audit.BookQuota
