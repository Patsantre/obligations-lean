import Audit.BookAccordTests
import Obligations.Setoff
namespace Obligations.Audit.BookOffset
open Setoff BookOverdue

def posting (a b cap : Nat) : Setoff.Match :=
  ⟨"n",day 1,day 2,0,0,min cap (min a b),("b","b")⟩

theorem maximal (a b cap u : Nat) :
    u = (posting a b cap).units ↔
      u ≤ a ∧ u ≤ b ∧ u ≤ cap ∧ (u = a ∨ u = b ∨ u = cap) := by
  simp [posting]
  omega

theorem conserve (xs : List Setoff.Match) :
    xs.foldl (fun n x => n+(x.activePart.hi-x.activePart.lo)) 0 =
    xs.foldl (fun n x => n+(x.passivePart.hi-x.passivePart.lo)) 0 := by
  have h (x y : Nat) : x+y-x = y := by omega
  simp [Setoff.Match.activePart,Setoff.Match.passivePart,h]
end Obligations.Audit.BookOffset
