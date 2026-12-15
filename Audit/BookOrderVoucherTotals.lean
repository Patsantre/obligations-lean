import Audit.BookOrderVoucherBalance
import Audit.BookOrderVoucherCase
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem cuts :
    totalCredit standard OrderAudit.raw.debt ⟨5,0⟩ = 0 ∧
    totalCredit standard OrderAudit.raw.debt ⟨5,1⟩ = 200 ∧
    totalCredit standard OrderAudit.raw.debt ⟨5,2⟩ = 300 ∧
    totalCredit standard OrderAudit.raw.debt ⟨6,2⟩ = 450 ∧
    totalCredit (previous :: standard) OrderAudit.raw.debt ⟨6,2⟩ = 450 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem example_balance :
    conserved one [()] (fun _ => enteredIV) (fun _ => Rival.report 150)
      (fun _ => 200) (also ⟨5,3⟩) (fun _ => 1000) standard :=
  actual_balance _ _ _ _ _ _ _ _ _ _ _ _ _ _ (verified ⟨0,by decide⟩ (fun _ => none))

end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
