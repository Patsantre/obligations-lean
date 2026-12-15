import Audit.BookCurrencyWindow
import Audit.BookUseTests

namespace Obligations.Audit.BookCurrencyWindowTests
open Consistency Composition PaymentAllocation BookWires BookPayments BookReadings BookCurrency
open BookPaymentLiabilityTests BookWireTests BookUseTests

def floating : BookCurrency.Terms := {clause .first with evidence :=
  ⟨fun _ n => .centralBank (if n < 2 then ratio else ⟨14,3,by decide,by decide⟩),
   fun _ _ _ => .undetermined⟩}

def unavailable : BookCurrency.Terms := {floating with evidence :=
  ⟨fun _ n => if n < 2 then .centralBank ratio else .missing,fun _ _ _ => .undetermined⟩}

def tiny : BookCurrency.Terms :=
  ⟨1,.conventional "В",.official,0,.agreedHalfUp,
    ⟨fun _ _ => .centralBank ⟨1,3,by decide,by decide⟩,fun _ _ _ => .undetermined⟩⟩

example : replay rs sarbash tiny .first 0 = .ok (initial tiny) ∧
    evaluate rs sarbash tiny id .second 4 = .ok (initial tiny) := ⟨rfl,rfl⟩

example : window w rs sarbash floating (fun _ => 0) .first 4 = .ok () := rfl
example : window w rs sarbash unavailable id .first 4 = .error (.issue 2 .rateEvidenceMissing) := rfl
example : window w rs sarbash floating id .first 1 = .ok () ∧
    window w rs sarbash floating id .first 4 = .error (.mismatch 2 1000 3000) := ⟨rfl,rfl⟩

theorem incompatible (book : Nat → DesignatedPayment.Accounts sales)
    (l : WireBook.Ledger w book) :
    ¬ ∀ n, n ≤ h.cut.day → ∃ z, evaluate rs sarbash floating id .first n = .ok z ∧
      Witness CurrencyConsistency.model
        (assessAt (s := sales) sarbash (atDay floating id n) .first n z)
        (sales.buyer,sales.seller,⟨rate sarbash (atDay floating id n),
          .ok ((book n).debt .first).principal⟩) := by
  intro valid
  have bad := (window_exact w h rs sarbash floating id .first book l).mpr valid
  change Except.error (Problem.mismatch 2 1000 3000) = Except.ok () at bad
  contradiction

end Obligations.Audit.BookCurrencyWindowTests
