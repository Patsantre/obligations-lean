import Audit.BookOrderTests
import Audit.BookOrderAutomatic
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed) (same first : Bool)
local notation "J" => Archive.journal (eventFile policy delta same first)

theorem read_all :
    audit J (receipts same) one (fun _ _ => true) [()] = some true := by
  cases same <;> cases first <;> rfl

theorem realized (f : Policy String) :
    complete105 (sample delta same first) f one (reference ∘ one) (fun _ _ => true) :=
  (automatic105 _ _ _ _ (sample_filed delta same first f) [()]
    (by intro i; cases i; simp)).mp (read_all delta same first)

example : audit {J with sales := []} (receipts same) one (fun _ _ => true) [()] = none := by
  cases same <;> cases first <;> rfl

example : audit (eventFile policy delta true true).journal (receipts false)
    one (fun _ _ => true) [()] = some false := by rfl
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
