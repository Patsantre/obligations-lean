import Audit.BookVersionsCatalogTest
import Audit.BookVersionsCatalogStable
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

open Catalog

theorem all_open (n : Pending) (first last : Observed) (locked : Bool) :
    inspectPair locked n.val first.val last.val = none ↔
      Catalog.uniform (addOpen (records n first last)) (retainLocks (fun _ => locked = true)) := by
  rw [extension _ _ (ready_records n first last locked),inspect_exact]

-- Искусственные строки проверяют сопоставление, без предположения о допустимости досье.
def gapRow : Catalog.Row :=
  { snapshot false 15 17 18 false with
    hearing := stampOf (BookSanctions.hearing (ctx tiny)).assessment
    award := some none
    amount := none }

def samples : Nat → Catalog.Row
  | 0 => gapRow
  | 1 => {gapRow with award := none}
  | 2 => {gapRow with award := some (some 0)}
  | 3 => snapshot false 15 17 18 false
  | 4 => snapshot false 15 17 18 true
  | 5 => {snapshot false 15 17 18 true with
            loss := stampOf (BookBankGap.losses BookBankGap.unresolved)}
  | _ => {gapRow with hearing := {gapRow.hearing with known := ⟨100,0⟩}, award := some (some 0)}

theorem synthetic :
    diagnose samples [] = none ∧
    diagnose samples [0,1,1,0,3,5,6] = none ∧
    diagnose samples [0,1,2] = some (0,2,.award none (some 0)) ∧
    diagnose samples [1,3,5,4] = some (3,4,.bank 17 18) ∧
    diagnose samples [4,5,3] = some (4,3,.bank 18 17) := by decide

end Obligations.Audit.BookFill.Versions.Tests
