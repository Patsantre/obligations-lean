import Audit.BookIndemnifyTests
import Obligations.Discharge
namespace Obligations.Audit.BookExtents
open Discharge BookStaff

def duty (n : Nat) (divisible : Bool) : Duty Nat Nat :=
  ⟨{schedule := ⟨claim,time,n,[],[],time⟩},divisible⟩

def units (n a b : Nat) (divisible : Bool) :=
  ((duty n divisible).range (.part ⟨a,b⟩)).map (fun p => p.hi-p.lo)

theorem exactRange (n a b : Nat) (divisible : Bool) :
    units n a b divisible = .ok (b-a) ↔
      a ≤ b ∧ b ≤ n ∧ (divisible = false → a = 0 ∧ b = n) := by
  cases divisible <;> simp [units,duty,Duty.range,Delay.Case.whole ]
  all_goals split <;> simp_all [Except.map] <;> omega

end Obligations.Audit.BookExtents
