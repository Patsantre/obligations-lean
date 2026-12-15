import Audit.BookWindowExact
namespace Obligations.Audit.BookWindow
open AssignedSetoff BookStrict
open Surety (Moment)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def moment (k : Nat) : Moment := ⟨10,k⟩

def staged (a b cap : Nat) :=
  let v := file 5 7 cap (moment 0)
  let dates : List Delay.Entry := [⟨moment a,2⟩,⟨moment b,3⟩]
  {v with notice := {v.notice with active := {v.notice.active with term := .dated dates}}}

def sums (m : Mode) (a b cap lo hi : Nat) :=
  (outcomes (staged a b cap) m (moment lo) (moment hi)).map amount

theorem interior :
    amount (post (staged 2 5 5) .author (moment 0)) = .ok 0 ∧
    amount (post (staged 2 5 5) .author (moment 3)) = .ok 2 ∧
    amount (post (staged 2 5 5) .author (moment 6)) = .ok 5 := by
  exact ⟨rfl,rfl,rfl⟩

theorem readings :
    amount (post (staged 2 5 5) .author (moment 3)) = .ok 2 ∧
    amount (post (staged 2 5 5) .later (moment 3)) = .ok 5 := by exact ⟨rfl,rfl⟩
end Obligations.Audit.BookWindow
