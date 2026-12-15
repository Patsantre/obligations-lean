import Audit.BookRefineScale
namespace Obligations.Audit.BookRefine
open BookCascade BookImpute
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def need : Tiers → Nat → Nat
  | [],_ => 1
  | g::gs,p => if total g ≤ p then need gs (p-total g) else total g

theorem positive (gs : Tiers) (p : Nat) : 0 < need gs p := by
  induction gs generalizing p with
  | nil => exact Nat.zero_lt_succ _
  | cons g gs ih =>
    rw [need]
    split
    · exact ih _
    omega

theorem empty (gs : Tiers) : integral gs 0 := by
  induction gs <;> simp_all [integral,fits,Nat.dvd_zero]

theorem enough (b : Amounts) (gs : Groups) (p k : Nat) (h : need (view b gs) p ∣ k) :
    integral (view (times k b) gs) (k*p) := by
  induction gs generalizing p with
  | nil => trivial
  | cons g gs ih =>
    simp only [view,List.map_cons,need] at h
    simp only [view,List.map_cons,integral,mass,Nat.mul_min_mul_left,← Nat.mul_sub_left_distrib]
    split at h
    · rename_i le
      rw [Nat.min_eq_right le]
      exact ⟨fun _ _ => Nat.dvd_mul_right ..,ih _ h⟩
    rename_i lt
    have le : p ≤ total (g.map b) := by omega
    rw [Nat.min_eq_left le,Nat.sub_eq_zero_of_le le,Nat.mul_zero]
    refine ⟨?_,empty _⟩
    intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    change _ ∣ k*p*(k*b i)
    rw [product]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans h (Nat.dvd_mul_right ..))

def unitFor (s : Step) (b : Amounts) :=
  match issue b s.groups s.wire.units with
  | none => 1
  | some _ => need (view b s.groups) s.wire.units

theorem oneStep (s : Step) (b : Amounts) :
    0 < unitFor s b ∧ issue (times (unitFor s b) b) s.groups (unitFor s b*s.wire.units) = none := by
  unfold unitFor
  split
  · rename_i e
    have a : times 1 b = b := by funext i; simp [times]
    simp [a,e]
  exact ⟨positive ..,(clean ..).mpr (enough _ _ _ _ (Nat.dvd_refl _))⟩

end Obligations.Audit.BookRefine
