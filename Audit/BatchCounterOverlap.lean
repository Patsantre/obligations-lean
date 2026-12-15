import Audit.BatchCounterLater
import Audit.BatchCounterBalance

namespace Obligations.Audit.BatchCounterOverlap
open BatchCounterLater BatchCounterClosed BatchCounterBands JournalDelta
open BatchCounterExample (loan dir i1 i2)
open ConfirmedCoverage
open Subsidiary (Portion)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def portions (b : Discharge.Book String String) :=
  (b.history loan.target ⟨10,0⟩ ⟨10,0⟩).map (fun c => closed c ⟨10,0⟩ ⟨10,0⟩)

def old : List Portion := [⟨0,50⟩]
def final : List Portion := [⟨0,50⟩,⟨0,100⟩]

theorem actual :
    portions book = .ok old ∧
    (finalBook f dir [i1,i2]).map portions = some (.ok final) ∧
    slices loan.target vs = [⟨0,100⟩] := by
  rw [finalBook,collected]
  exact ⟨rfl,rfl,rfl⟩

theorem differenceExplained :
    priorOverlap 500 old (slices loan.target vs) = 50 ∧
    other 500 old final (slices loan.target vs) = 0 ∧
    BookGrowth.added 500 final old = 0 ∧
    BookGrowth.added 500 old final = 50 := by
  rw [actual.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem adjusted (n m : Nat) (before : book.remaining loan.target ⟨10,0⟩ ⟨10,0⟩ = .ok n)
    (after : (finalBook f dir [i1,i2]).map (fun b => b.remaining loan.target ⟨10,0⟩ ⟨10,0⟩) =
      some (.ok m)) :
    m + charge loan.target vs = n + priorOverlap 500 old (slices loan.target vs) := by
  have x := Except.ok.inj (before.symm.trans balances.1)
  have y := Except.ok.inj (Option.some.inj (after.symm.trans balances.2.1))
  rw [x,y,balances.2.2,differenceExplained.1]

end Obligations.Audit.BatchCounterOverlap
