import Audit.BookProceedsChecks
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def interval (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => p (lo+n) && interval p lo n

theorem fromInterval (p : Nat → Bool) (lo size : Nat) (h : interval p lo size = true)
    (n : Nat) (lower : lo ≤ n) (upper : n < lo+size) : p n = true := by
  induction size with
  | zero => omega
  | succ size ih =>
    rw [interval,Bool.and_eq_true] at h
    by_cases eq : n = lo+size
    · exact eq.symm ▸ h.1
    exact ih h.2 (by omega)

def span (p : Nat → Bool) (lo hi : Nat) :=
  ∀ n, lo ≤ n → n < hi → p n = true

theorem joinSpan {p : Nat → Bool} {lo mid hi : Nat}
    (a : span p lo mid) (b : span p mid hi) : span p lo hi := by
  intro n lower upper
  by_cases h : n < mid
  · exact a n lower h
  exact b n (by omega) upper

theorem checkedSpan (p : Nat → Bool) (lo size : Nat) (ok : interval p lo size = true) :
    span p lo (lo+size) := fromInterval p lo size ok

end Obligations.Audit.BookEarlySale
