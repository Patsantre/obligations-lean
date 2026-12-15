import Audit.BookVersionsCatalogData
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192


open Catalog
set_option maxHeartbeats 150000

def snapshot (locked : Bool) (n : Nat) (a b : Int) (i : Bool) : Catalog.Row :=
  ⟨stampOf (BookSanctions.hearing (ctx pending)).assessment,
   if i then some (some 16) else if locked then some (some n) else none,
   stampOf (BookBankGap.losses BookBankGap.actual),
   some ((if i then b else a) + (BookCashBankTests.award2.grossLiability : Int))⟩

def inspectPair (locked : Bool) (n : Nat) (a b : Int) :=
  diagnose (snapshot locked n a b) [false,true]

variable (n : Pending) (first last : Observed) (locked : Bool)

theorem snapshots : snapshot locked n.val first.val last.val =
    fun i => Catalog.row (records n first last i) locked := by
  funext i
  cases i <;> cases locked <;> rfl

theorem inspect_exact :
    inspectPair locked n.val first.val last.val = none ↔
      Catalog.uniform (records n first last) (fun _ => locked = true) := by
  rw [inspectPair,snapshots]
  exact Catalog.check_exact (records n first last) (fun _ => locked)
    (ready_records n first last locked) [false,true] (by intro i; cases i <;> simp)

theorem flagged : inspectPair true 15 17 17 =
      some (false,true,.award (some 15) (some 16)) ∧
    inspectPair false 15 17 17 = none ∧
    inspectPair false 15 17 18 =
      some (false,true,.bank (17 + (BookCashBankTests.award2.grossLiability : Int))
        (18 + (BookCashBankTests.award2.grossLiability : Int))) := by decide

end Obligations.Audit.BookFill.Versions.Tests
