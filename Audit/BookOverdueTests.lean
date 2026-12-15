import Audit.BookMitigateTests
import Obligations.DelayRemedies
namespace Obligations.Audit.BookOverdue
open Delay BookStaff
open Surety (Moment)

def day (n : Nat) : Moment := ⟨n,0⟩
def gap (a b : Nat) : Barrier Nat Nat :=
  let y := evidence (some true)
  ⟨claim,6,20,.creditor,⟨0,1⟩,day a,y,some (day b,y),.refusedTender y y,y,y,[]⟩
def history (a b : Nat) : Case Nat Nat :=
  {schedule := ⟨claim,time,1,[⟨time,1⟩],[],day 20⟩,barriers := [gap a b]}
def late (a b : Nat) :=
  (history a b).continuouslyLate ⟨0,1⟩ (day 7) (day 12) (day 20)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
theorem inside : late 8 10 = .ok (some false) := by rfl
theorem edge : late 12 13 = .ok (some true) := by rfl

theorem overlap (a b start loss : Nat) (span : a < b) (period : start < loss) :
    (∃ t, start ≤ t ∧ t < loss ∧ a ≤ t ∧ t < b) ↔
      (start < b ∧ a < loss) := by
  constructor
  · rintro ⟨t,_,_,_,_⟩; omega
  · intro h; exact ⟨max a start,by omega,by omega,by omega,by omega⟩
end Obligations.Audit.BookOverdue
