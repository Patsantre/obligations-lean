import Audit.BookLodgeClaimsComplete
namespace Obligations.Audit.BookLodgeScale
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open BookLodgeClaims

def denominator (d x : Nat) := if d = 0 then 1 else d / d.gcd x

theorem denominator_pos (d x : Nat) : 0 < denominator d x := by
  unfold denominator
  split
  · decide
  rename_i h
  have e := Nat.mul_div_cancel' (Nat.gcd_dvd_left d x)
  apply Classical.byContradiction
  intro z
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt z),Nat.mul_zero] at e
  exact h e.symm

theorem reduced (d x m : Nat) (pos : 0 < d) :
    d ∣ m*x ↔ denominator d x ∣ m := by
  have div := Nat.mul_div_cancel' (Nat.gcd_dvd_left d x)
  have gp := Nat.gcd_pos_of_pos_left x pos
  rw [denominator,if_neg (Nat.ne_of_gt pos)]
  constructor
  · intro h
    have u := Nat.dvd_gcd (Nat.dvd_mul_left d m) h
    rw [Nat.gcd_mul_left,Nat.mul_comm m] at u
    obtain ⟨q,eq⟩ := u
    exact ⟨q,Nat.eq_of_mul_eq_mul_left gp (by rw [← Nat.mul_assoc,div,eq])⟩
  rintro ⟨q,rfl⟩
  obtain ⟨z,hz⟩ := Nat.gcd_dvd_right d x
  refine ⟨q*z,?_⟩
  calc
    _ = d / d.gcd x * q * (d.gcd x * z) := by rw [← hz]
    _ = (d.gcd x * (d / d.gcd x)) * (q*z) := by ac_rfl
    _ = _ := by rw [div]

def units (m : Nat) (a : Amounts) : Amounts := ⟨m*a.first,m*a.second⟩

theorem sumUnits (m : Nat) (a : Amounts) : (units m a).total = m*a.total :=
  (Nat.mul_add ..).symm

def capacity (b : Amounts) : Order → Nat
  | .only .first => b.first
  | .only .second => b.second
  | _ => b.total

def factor (b : Amounts) (n : Nat) : Order → Nat
  | .proportional => denominator b.total (n*b.first)
  | _ => 1

theorem factor_pos (b : Amounts) (n : Nat) (o : Order) : 0 < factor b n o := by
  cases o <;> simp [factor,denominator_pos]

theorem shareDiv (m d n x : Nat) (pos : 0 < m) (debt : 0 < d) :
    m*d ∣ m*n*(m*x) ↔ denominator d (n*x) ∣ m := by
  rw [← reduced _ _ _ debt,show m*n*(m*x) = m*(m*(n*x)) by ac_rfl]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,Nat.eq_of_mul_eq_mul_left pos (by rwa [← Nat.mul_assoc m d q])⟩
  exact Nat.mul_dvd_mul_left m

theorem representable (m : Nat) (b : Amounts) (n : Nat) (o : Order) (pos : 0 < m) (hn : 0 < n) :
    fitsOrder (units m b) (m*n) o ↔ n ≤ capacity b o ∧ factor b n o ∣ m := by
  have le (a : Nat) : m*n ≤ m*a ↔ n ≤ a :=
    ⟨fun h => Nat.le_of_mul_le_mul_left h pos,Nat.mul_le_mul_left _⟩
  cases o with
  | only side => cases side <;> simp [fitsOrder,units,capacity,factor,le]
  | firstThen side => simp [fitsOrder,capacity,factor,sumUnits,le]
  | proportional =>
    simp only [fitsOrder,capacity,factor,sumUnits,le]
    apply and_congr_right
    intro cap
    have div := shareDiv m b.total n b.first pos (Nat.lt_of_lt_of_le hn cap)
    refine ⟨fun h => div.mp h.1,fun h => ⟨div.mpr h,?_⟩⟩
    have both : m*b.total ∣ m*n*(m*b.first) + m*n*(m*b.second) := by
      rw [← Nat.mul_add,← Nat.mul_add]
      exact Nat.dvd_mul_left ..
    have sub := Nat.dvd_sub (Nat.le_add_right _ _) both (div.mpr h)
    rw [Nat.add_sub_cancel_left] at sub
    exact sub

end Obligations.Audit.BookLodgeScale
