import Audit.BookCeilingTests
import Obligations.Responsibility
namespace Obligations.Audit.BookForce
open Responsibility
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

def yes (d : Nat) := Evidence.decided true ⟨d,0⟩
def event (a b c d start stop : Nat) : Hindrance Nat :=
  ⟨0,.externalEvent,⟨start,0⟩,some ⟨stop,0⟩,yes a,yes b,yes c,yes d⟩

def check (a b c d start stop t k : Nat) :=
  (event a b c d start stop).qualifies ⟨t,0⟩ ⟨k,0⟩

theorem threshold (a b c d start stop t k : Nat) :
    check a b c d start stop t k =
      if t < start ∨ stop ≤ t then some false
      else if max (max a b) (max c d) ≤ k then some true else none := by
  simp [check,event,Hindrance.qualifies,yes,Option.any,Moment.before,Evidence.atTime]
  split
  · simp_all
  · repeat' first | rfl | omega | split

theorem boundary : check 2 4 3 8 5 7 6 7 = none ∧
    check 2 4 3 8 5 7 6 8 = some true ∧ check 2 4 3 8 5 7 7 8 = some false := by
  exact ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookForce
