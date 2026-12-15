import Audit.BookFixedTests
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
noncomputable def file (corrected latest : Bool) (other : Nat) (seq : Sequence)
    (mode : t = pending ∨ t = tiny ∨ t = policy) (valid : BookSanctions.valid Q) :
    Issue (archive t delta corrected) (statements corrected) sarbash := by
  have court : courtAt (archive t delta corrected) (courtId Q) = some Q := by simp [courtAt,archive,unique]
  have amt : amountAt (archive t delta corrected) (bankId bankEntry) = some delta.val := rfl
  have bank : Events.bankAt (archive t delta corrected) (bankId bankEntry) = some bankEntry := by
    simp [Events.bankAt,archive,unique]
  have claim : sameClaim limited Q (report corrected latest).base := by
    cases corrected <;> cases latest <;> exact limited_run.2.2.2.2.1
  exact issueFrom limited Q ⟨none,.prohibited⟩ 1500 other c 1500 (statements corrected) endDate (date latest)
    (report corrected latest) 40 staff (evidence true) none ordinary provedIV (fun _ => false) (dueAt corrected latest) enteredIV (account corrected latest)
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta.val) invoice true 50 continued j groupCase repair returned (atCounter t)
    (finish true true true true seq) (archive t delta corrected) valid rfl (derive corrected latest).1
    limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide)
    claim (fault_valid true) staff_link (by rfl) staff_valid (by unfold balancedBefore; decide)
    (derive corrected latest).2.1 (derive corrected latest).2.2.1 (finish_ok true true true true seq) check2 rfl rfl
    (counter_open t mode valid) repairOK invoice_link path_ok attempt_ok (derive corrected latest).2.2.2
    ((BookBankGap.test_exact BookBankGap.actual delta.val sarbash).mpr
      ((BookBankGap.actual_range delta.val).mpr delta.property))
    rfl (entryAt t delta corrected latest) bank court (fun _ h => amt.trans h)



variable (other : Bool → Nat) (seq : Bool → Sequence) (corrected : Bool) (f : Policy String)
noncomputable def files (mode : t = pending ∨ t = tiny ∨ t = policy)
    (valid : BookSanctions.valid Q) (i : Bool) :=
  file t delta corrected i (other i) (seq i) mode valid

local notation "Files" => files t delta other seq corrected kind ok

theorem raw : describes Files f input := by
  intro i
  exact Eq.refl (input i)

theorem base105 :
    Sales.Timed.joint (certified Files f) (ties (applyPolicy (submissions Files) f)) :=
  certified105 Files f

end Versions
end Obligations.Audit.BookFill.ChargeTests
