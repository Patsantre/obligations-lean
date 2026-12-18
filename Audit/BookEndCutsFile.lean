import Audit.BookFaultCutsComplete
import Audit.BookWindupTests
namespace Obligations.Audit.BookEndCuts
open Discharge BookPaper
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false

def papers := account 225 25 100
def possible (n : Nat) := ∃ r, r ≤ papers.contested ∧ residual papers r = n

theorem interval (n : Nat) : possible n ↔ 225 ≤ n ∧ n ≤ 325 :=
  attainable papers n

def applied (n paid x y cut : Nat) (reg divisible : Bool) :=
  BookExtents.units n 0 paid divisible = .ok (paid-0) ∧
  ∃ d, BookAccord.finish x y reg = some d ∧ d ≤ cut

theorem timing (n paid x y cut : Nat) (reg divisible : Bool) :
    applied n paid x y cut reg divisible ↔
      paid ≤ n ∧ (divisible = false → paid = n) ∧ x ≤ cut ∧ (reg = true → y ≤ cut) := by
  rw [applied,BookExtents.exactRange,BookAccord.laterDate]
  cases reg <;> simp [Nat.max_le,and_assoc]

theorem sides (u : Confusion.Union Nat) :
    BookUnion.after u 10 = BookUnion.after u 20 ↔
    (10 ∈ u.predecessors ∨ 10 = u.successor) ∧ (20 ∈ u.predecessors ∨ 20 = u.successor) :=
  BookUnion.same _ _ _ (by decide)

end Obligations.Audit.BookEndCuts
