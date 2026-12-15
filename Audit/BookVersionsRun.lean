import Audit.BookVersionsPair
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def ids := [false,true]

def both (link : Bool → Bool → Topic → Bool) :=
  (compute (supplied BookBankGap.unresolved offsets) link ids).map fun x => (x false,x true)

def data (n : Nat) (first last : Int) (i : Bool) : Inputs :=
  ⟨some (if i then 16 else n),BookBankGap.actual,some (if i then last else first)⟩

def run (n : Nat) (first last : Int) := check (data n first last) joinAll ids

theorem boundaries :
    run 16 17 17 = true ∧ run 15 17 17 = false ∧ run 16 17 18 = false ∧
      run 16 31 31 = false := by decide

theorem feeConflict : both joinAll = none ∧ both joinLoss = some (⟨0,4,3⟩,⟨0,12,11⟩) := by decide

end Obligations.Audit.BookFill.Versions.Tests
