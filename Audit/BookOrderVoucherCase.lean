import Audit.BookOrderVoucherTests
import Audit.BookOrderVoucherFinal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed) (f : Policy String)
local notation "J" => Archive.journal (eventFile policy delta true true)
local notation "DS" => sample delta true true
local notation "EX" => also (Moment.mk 5 3)

def checkAll (docs : List (Voucher String)) :=
  verify J (receipts true) one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) EX (fun _ => 1000) flag docs

theorem same_order : scheduled DS f one [()] flag :=
  (ordered_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sample_filed delta true true f)
    (by intro i; cases i; simp) (verified delta f)).mp (by rfl)

theorem swap_counterexample :
    Slices.run delta 150 (ledger swapped) = some true ∧
    checkAll delta standard = some true ∧ checkAll delta swapped = some false := by
  have eq (docs : List (Voucher String)) : checkAll delta docs =
      (check delta docs).map (fun pass => pass && admits J (receipts true) one [()] flag) := rfl
  rw [eq,eq,accepted,swap_rejected]
  exact ⟨swap_missed delta,by rfl,rfl⟩
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
