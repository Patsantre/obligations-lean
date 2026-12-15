import Audit.BookProceedsCases
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open BookCashContractTests (j)
open BookSuretyPayment
open PersonalLiquidationConsistency (Sequence)

variable {I : Type} (which : I → Bool) (other : I → Nat) (seq : I → Sequence)
  (t : BookSanctions.Terms String String)
  (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid (ctx t))
  (delta : Observed) (f : Policy String)

noncomputable def archivePlan (mode : t = pending ∨ t = tiny ∨ t = policy)
    (valid : BookSanctions.valid (ctx t)) (i : I) :=
  calculatedCase t delta (which i) (other i) (seq i) mode valid

local notation "Cases" => archivePlan which other seq t delta kind ok
theorem calculated105 :
    let expanded := Sales.detailed notices (Sales.bookAt Cases f) (Sales.issue Cases f)
    JointlyRealizable (simultaneous105 expanded (links expanded) (historiesFrom expanded)
      (ties (applyPolicy (Sales.trials Cases) f))) :=
  Sales.from_sales Cases f

theorem pending_from_events :
    let ds := archivePlan which other seq pending delta (Or.inl rfl) BookSanctionTests.before
    let expanded := Sales.detailed notices (Sales.bookAt ds f) (Sales.issue ds f)
    JointlyRealizable (simultaneous105 expanded (links expanded) (historiesFrom expanded)
      (ties (applyPolicy (Sales.trials ds) f))) :=
  calculated105 which other seq pending (.inl rfl) BookSanctionTests.before delta f

end Obligations.Audit.BookFill.ChargeTests
