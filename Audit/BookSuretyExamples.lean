import Audit.BookSuretyProgram
import Audit.BookChronologyTests
namespace Obligations.Audit.BookSuretyPayment.Tests
open Surety BookReadings BookChronology.Tests
open BookChronology (finish)

theorem uncertain (other : Nat) (o : Ledger) :
    possible p out 100 40 other cut 13 20 [suit ⟨7,0⟩ 90] sarbash o ↔
      ∃ n, (10 ≤ n ∧ n ≤ 20) ∧ o = record p 100 40 other n := by
  obtain ⟨run,before,after,balance⟩ := raw
  exact ((program p out 100 40 other cut 13 20 sarbash run before after (by decide)
    (by decide) (by decide) balance).2 [suit ⟨7,0⟩ 90]).1 o

def large := {p with suretyPayment := ⟨9,110⟩}
def journal := finish large ⟨40,70,60⟩

theorem overpaid (other : Nat) :
    let o := record large 100 40 other 0
    possible large journal 100 40 other cut 13 0 [] sarbash o ∧
      o .credit = some 40 ∧ o .excess = some 70 ∧ o .repeated = some 60 ∧
      o .closing = some 0 ∧ o .untouched = some other ∧ o .surviving = some 0 := by
  have all := (program large journal 100 40 other cut 13 0 sarbash (by rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by rfl)).2 []
  exact ⟨(all.1 _).mpr ⟨0,⟨by decide,by decide⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mismatch (other : Nat) (o : Ledger) :
    ¬possible large out 100 40 other cut 13 0 [] sarbash o := by
  intro w
  have h := ((exact_result large out 100 40 other cut 13 0 [] sarbash (by decide) o).mp w).1
  have bad : (20 : Nat) = 40 := Option.some.inj h
  contradiction

end Obligations.Audit.BookSuretyPayment.Tests
