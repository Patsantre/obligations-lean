import Audit.BookRuleClosureAccrual
import Audit.BookProceedsOutcomes
namespace Obligations.Audit.BookRuleClosure
open BookEarlySale Damages.DefaultInterest CurrencyClause
open BookFill (dueBase)
set_option maxRecDepth 1800
set_option maxHeartbeats 4000000


theorem daily (n : Nat) :
    let x := InterestForUse.dailyAmount n 3650 .common
    x.numerator * 1000 = n * x.denominator := by
  let x := InterestForUse.dailyAmount n 3650 .common
  have h : x.numerator * 3650000 = n * 3650 * x.denominator :=
    Nominal.reducedValue (n*3650) 3650000 (by decide)
  rw [Nat.mul_right_comm n 3650] at h
  change x.numerator * 1000 = n * x.denominator
  omega

theorem plusThree (x : Nominal) (n : Nat) (h : x.numerator * 1000 = n * x.denominator) :
    let y := InterestForUse.add 3 x
    y.numerator * 1000 = (3000+n) * y.denominator := by
  let y := InterestForUse.add 3 x
  have v : y.numerator * (1*x.denominator) =
      (3*x.denominator + x.numerator*1)*y.denominator :=
    Nominal.reducedValue _ _ (Nat.mul_pos (by decide : 0 < 1) x.positive)
  rw [Nat.one_mul,Nat.mul_one] at v
  change y.numerator * 1000 = (3000+n) * y.denominator
  apply Nat.eq_of_mul_eq_mul_right x.positive
  rw [Nat.mul_right_comm,v,Nat.mul_right_comm _ y.denominator,
    Nat.add_mul,h,Nat.mul_right_comm 3,Nat.mul_right_comm _ y.denominator,← Nat.add_mul]

theorem value (n : Nat) :
    (raw n).exact.numerator * 1000 = (3000+n)*(raw n).exact.denominator := by
  cases n with
  | zero => rfl
  | succ n => exact plusThree _ _ (daily (n+1))

def finish (x : Accrued) : Except (Damages.DefaultInterest.Issue String) Accrued :=
  if x.exact.numerator % x.exact.denominator = 0 then
    .ok {x with amount := x.exact.numerator / x.exact.denominator}
  else .error .rounding

theorem finishEq (x : Accrued) : x.close (Key := String) .exact = finish x := by
  simp only [Accrued.close,Nominal.quote,Rate.quote,Rate.one,Nat.mul_one,Nat.one_mul,finish]
  split <;> rfl

theorem integral (x : Nominal) (n : Nat)
    (v : x.numerator * 1000 = (3000+n)*x.denominator) :
    x.numerator % x.denominator = 0 ↔ n % 1000 = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    have d := Nat.div_mul_cancel h
    rw [← d,Nat.mul_right_comm] at v
    have eq := Nat.eq_of_mul_eq_mul_right x.positive v
    omega
  intro h
  refine ⟨3+n/1000,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1000)
  rw [v,Nat.mul_assoc,show (3+n/1000)*1000 = 3000+n by omega,Nat.mul_comm]

theorem calculate (n : Nat) :
    (raw n).close (Key := String) .exact =
      if n % 1000 = 0 then .ok {raw n with amount := 3+n/1000} else .error .rounding := by
  rw [finishEq,finish]
  simp only [integral _ _ (value n)]
  split
  · next h =>
      have v := value n
      have d := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ((integral _ _ v).mpr h))
      rw [← d,Nat.mul_right_comm] at v
      have eq := Nat.eq_of_mul_eq_mul_right (raw n).exact.positive v
      rw [show (raw n).exact.numerator / (raw n).exact.denominator = 3+n/1000 by omega]
  rfl

theorem priceCriterion (e : Edit) :
    priced e ↔ (e.face-1100) % 1000 = 0 := by
  simp only [priced,exactCheck,snapshot,calculate]
  split <;> simp_all

theorem failure (e : Edit) :
    assess e = .error .rounding ↔ (e.face-1100) % 1000 ≠ 0 := by
  rw [snapshot,calculate]
  split <;> simp_all

end Obligations.Audit.BookRuleClosure
