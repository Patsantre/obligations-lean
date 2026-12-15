import Audit.BookGroundTests
import Audit.BookGroundScenarios
namespace Obligations.Audit.BookGround
open Consistency Composition BookReadings BookChronology BookFill BookFill.ChargeTests
open BookSanctionTests BookFill.Identity BookCoherence BookSuretyPayment
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false
local notation "Large" => instanceAtDate n hn true

def admits (i : Bool) (xs : Lawsuits String String) (v : Nat) :=
  let t := summaryOf (receive cappedOut 5 (if i then majorSale else partialSale)) endDate
    (if i then 9 else 8) xs
  let a := if i then 300 else 500
  decide (lo a t ≤ v ∧ v ≤ hi a t)

theorem decide_exact (i : Bool) (xs : Lawsuits String String) (v : Nat) :
    admits i xs v = true ↔ reachable (instanceAtDate n hn i) xs v := by
  unfold admits
  simp only [decide_eq_true_eq]
  exact (amounts n hn i xs v).symm

theorem frozen_failure :
    ∃ xs ys, obstruction Small (fun _ _ => ()) (fun _ _ => True) xs ys :=
  (failure105 ..).mp (no_constant n hn)

theorem empty_and_late :
    ∃ m, printed Small (byDocket Small) m ∧ m [] = 0 ∧ m [ChargeTests.later] = 500 := by
  obtain ⟨_,w,h⟩ := one_archive105 Small
  obtain ⟨m,s,hit⟩ := read Small _ w h
  exact ⟨m,(printed_exact ..).mpr s,(choices105 n hn _).2.2.2.mp ⟨w,h,hit []⟩,
    (choices105 n hn _).2.1.mp ⟨w,h,hit [ChargeTests.later]⟩⟩
end Obligations.Audit.BookGround
