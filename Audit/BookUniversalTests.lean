import Audit.BookUniversalFixed
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open BookCashContractTests (j)
open BookSuretyPayment
open PersonalLiquidationConsistency (Sequence)

variable (t : BookSanctions.Terms String String)
  (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid (ctx t))
local notation "Q" => ctx t
local notation "P" => snd2.suspension.get (by rfl)
variable (delta : Observed)

open Sales.Timed

namespace Versions
open Sales.Timed.Fixed

variable (other : Bool → Nat) (seq : Bool → Sequence) (corrected : Bool) (f : Policy String)
local notation "Files" => files t delta other seq corrected kind ok


theorem reuse_across_days :
    Universal.passes f Files (version Files f) ∧
    (Universal.passes f Files (fun _ _ => True) ↔ corrected = false) :=
  ⟨(Universal.same_solution f Files _).mpr (by_version t kind ok delta other seq corrected f),
    (Universal.same_solution f Files _).trans (frozen_exact t kind ok delta other seq corrected f)⟩

theorem revision_conflict :
    let ds := files t delta other seq true kind ok
    Universal.passes f ds (version ds f) ∧
      ¬ Universal.passes f ds (fun _ _ => True) := by
  have test := reuse_across_days t kind ok delta other seq true f
  exact ⟨test.1,fun h => (show true ≠ false by decide) (test.2.mp h)⟩

end Versions
end Obligations.Audit.BookFill.ChargeTests
