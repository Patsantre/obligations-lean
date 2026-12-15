import Audit.BookDoubleTests
import Obligations.SecurityPayment
namespace Obligations.Audit.BookReserve
open SecurityPayment
variable {K P : Type}

theorem unique (f g : Fund) (a : f.received = g.received) (b : f.held = g.held)
    (c : f.toReturn = g.toReturn) (d : f.returned = g.returned)
    (e : f.used = g.used) (h : f.toContribute = g.toContribute) : f = g := by
  cases f; cases g; simp_all

theorem priority (f : Fund) (r d : Nat) :
    (f.release r).use d = (f.use d).release r ↔
      f.held = 0 ∨ r = 0 ∨ d = 0 ∨ r + d ≤ f.held := by
  constructor
  · intro h
    have := congrArg Fund.used h
    simp only [Fund.release, Fund.use, Security.draw] at this
    omega
  · intro h
    apply unique <;> simp only [Fund.release, Fund.use, Security.draw] <;> omega

def split (f : Fund) (r d k : Nat) := ((f.use k).release r).use (d-k)

theorem range (f : Fund) (r d x : Nat) :
    (∃ k, k ≤ d ∧ (split f r d k).used = f.used + x) ↔
      min (f.held-r) d ≤ x ∧ x ≤ min f.held d := by
  constructor
  · rintro ⟨k,h,e⟩
    simp only [split, Fund.release, Fund.use, Security.draw] at e
    omega
  · intro h
    refine ⟨x, by omega, ?_⟩
    simp only [split, Fund.release, Fund.use, Security.draw]
    omega

end Obligations.Audit.BookReserve
