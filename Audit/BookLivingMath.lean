import Audit.BookCurrencyMath
import Audit.MaintenanceConsistency
namespace Obligations.Audit.BookLiving
open MaintenanceIndexation
open CurrencyClause (Nominal Rounding)

def localLevel (x : Positive) : Minimum := ⟨.set x,none⟩

def protect (a : Nominal) (b : Nat) : Nominal :=
  if a.numerator < b*a.denominator then .whole b else a

def readAmount (a : Nominal) (r : Rounding) : Except Issue Nat := do
  let .ok n := a.quote .one r | throw .roundingNeeded
  return n

theorem protected_value (a : Nominal) (b x : Nat) (d : Positive)
    (h : a.numerator*d.val = x*a.denominator) :
    (protect a b).numerator*d.val = max x (b*d.val)*(protect a b).denominator := by
  unfold protect
  split
  · rename_i lt
    have e := Nat.mul_lt_mul_of_pos_right lt d.property
    rw [h,Nat.mul_assoc,Nat.mul_comm a.denominator,← Nat.mul_assoc] at e
    have g := Nat.lt_of_mul_lt_mul_right e
    simp [Nat.max_eq_right (Nat.le_of_lt g),Nominal.whole]
  · rename_i ge
    have e := Nat.mul_le_mul_right d.val (Nat.le_of_not_lt ge)
    rw [h,Nat.mul_assoc,Nat.mul_comm a.denominator,← Nat.mul_assoc] at e
    rw [Nat.mul_comm _ a.denominator,Nat.mul_comm x] at e
    rw [Nat.max_eq_left (Nat.le_of_mul_le_mul_left e a.positive)]
    exact h

theorem read_exact (a : Nominal) (x n : Nat) (d : Positive)
    (h : a.numerator*d.val = x*a.denominator) :
    readAmount a .exact = .ok n ↔ x = n*d.val := by
  have t : readAmount a .exact = .ok n ↔ a.quote .one .exact = .ok n := by
    unfold readAmount
    cases a.quote .one .exact <;> simp [pure,Except.pure]
  rw [t,BookCurrency.quote_iff]
  simp only [BookCurrency.quoted,CurrencyClause.Rate.one,Nat.mul_one,Nat.one_mul]
  constructor
  · intro p
    rw [p,Nat.mul_assoc,Nat.mul_comm a.denominator,← Nat.mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right a.positive h.symm
  intro p
  rw [p,Nat.mul_assoc,Nat.mul_comm d.val,← Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_right d.property h

def standard (old now : Positive) (prior : Nat) :=
  Method.subsistence (localLevel old) (localLevel now) prior

theorem indexed (p : Purpose) (direct : p ≠ .otherPayment) (base prior n : Nat)
    (old now : Positive) (term : Option Nat) :
    installmentAmount p base (standard old now prior) term .exact = .ok n ↔
      max (max (base*now.val) (max base prior*old.val)) (term.getD 0*old.val) = n*old.val := by
  let a := Nominal.reduced (base*now.val) old.val old.property
  have v := protected_value a (max base prior) _ old (Nominal.reducedValue ..)
  have w := protected_value _ (term.getD 0) _ old v
  have t := read_exact _ _ n old w
  cases p <;> first | exact t | contradiction

end Obligations.Audit.BookLiving
