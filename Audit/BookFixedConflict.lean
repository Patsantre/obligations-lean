import Audit.BookFixedDates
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

theorem frozen_exact :
    JointlyRealizable (Sales.Timed.Fixed.shared Files f (fun _ _ => True)) ↔ corrected = false := by
  have h := check105 Files f [false,true] (fun _ _ => true) input
    (raw t kind ok delta other seq corrected f) (by intro i; cases i <;> simp)
  have link : (fun _ _ : Bool => True) = (fun _ _ => true = true) := by
    funext _ _
    exact propext (iff_of_true trivial rfl)
  rw [link,h]
  cases corrected
  · exact iff_of_true scan.1 rfl
  rw [scan.2.1]
  exact iff_of_false (by intro h; cases h) (by decide)

theorem by_version :
    JointlyRealizable (Sales.Timed.Fixed.shared Files f (version Files f)) := by
  apply (version105 Files f (fun _ _ _ _ => Eq.refl (fun _ => false))).mpr
  intro i j _ _
  exact Eq.refl (2,provedIV.paymentId,provedIV.receiptId,provedIV.buyer,provedIV.effective,provedIV.quantity)

theorem changed_observation :
    let ds := files t delta other seq true kind ok
    Sales.Timed.joint (certified ds f) (ties (applyPolicy (submissions ds) f)) ∧
    JointlyRealizable (Sales.Timed.Fixed.shared ds f (version ds f)) ∧
    ¬ JointlyRealizable (Sales.Timed.Fixed.shared ds f (fun _ _ => True)) :=
  ⟨base105 t kind ok delta other seq true f,by_version t kind ok delta other seq true f,
    fun h => (show true ≠ false by decide) ((frozen_exact t kind ok delta other seq true f).mp h)⟩

end Versions
end Obligations.Audit.BookFill.ChargeTests
