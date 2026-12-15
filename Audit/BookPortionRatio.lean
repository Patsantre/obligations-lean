import Audit.BookPersonalTests
namespace Obligations.Audit.BookPortion
open ClaimTransfer

structure Row where
  balance : Nat
  assigned : Nat

def fits (p : Portion) (x : Row) := p.resolve x.balance = .ok x.assigned

theorem fraction (n d : Nat) (x : Row) :
    fits (.fraction n d) x ↔ 0 < d ∧ n ≤ d ∧ x.balance*n = x.assigned*d := by
  by_cases a : d = 0
  · simp [fits, Portion.resolve,a,throw,Except.error]
    cases x; intro h; cases h
  by_cases b : n > d
  · simp [fits,Portion.resolve,b,show ¬ n ≤ d by omega]
    intro h; cases h
  simp [fits, Portion.resolve,a,b,show 0 < d by omega,show n ≤ d by omega]
  constructor
  · intro h
    split at h
    rotate_left
    · cases h
    rename_i z
    have e : x.balance*n/d = x.assigned := Except.ok.inj h
    have u := Nat.mod_add_div (x.balance*n) d
    rw [e, Nat.mul_comm d,show x.balance*n%d = 0 by omega] at u
    exact by omega
  have h : 0 < d := by omega
  intro e
  rw [e]
  simp [Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left ..), Nat.mul_div_cancel _ h]
  rfl

end Obligations.Audit.BookPortion
