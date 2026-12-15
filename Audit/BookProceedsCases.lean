import Audit.BookProceedsTests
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

def generated : Archive String :=
  ⟨journal,[bankEntry],[Q],[(bankId bankEntry,delta.val)]⟩

def transferred (i : Bool) := Sales.Summary.split limited (statementAt i)
def accountFor : (i : Bool) → Collection String String (transferred i)
  | false => accountMinor
  | true => accountMajor

theorem saleDocuments (i : Bool) :
    ResaleOK limited (transferred i) provedIV (statementAt i).first.sold.day endDate ∧
    TitleOK limited (transferred i) provedIV endDate enteredIV (accountFor i) ∧
    sameDocument limited (transferred i) provedIV endDate enteredIV := by
  cases i
  · exact ⟨resaleMinor,registeredMinor,by rfl⟩
  exact ⟨resaleMajor,registeredMajor,by rfl⟩

noncomputable def calculatedCase (i : Bool) (other : Nat) (seq : Sequence)
    (mode : t = pending ∨ t = tiny ∨ t = policy) (valid : BookSanctions.valid Q) :
    Sales.Prepared (generated t delta) notices sarbash := by
  have court : courtAt (generated t delta) (courtId Q) = some Q := by simp [courtAt,generated,unique]
  have amt : amountAt (generated t delta) (bankId bankEntry) = some delta.val := rfl
  have bank : Events.bankAt (generated t delta) (bankId bankEntry) = some bankEntry := by
    simp [Events.bankAt,generated,unique]
  have claim : sameClaim limited Q (statementAt i).base := by
    cases i <;> exact limited_run.2.2.2.2.1
  exact Sales.fromNotices limited Q ⟨none,.prohibited⟩ 1500 other c 1500 notices endDate (date i)
    (statementAt i) 40 staff (evidence true) none ordinary provedIV enteredIV (accountFor i)
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta.val) invoice true 50 continued j groupCase repair returned (atCounter t)
    (finish true true true true seq) (generated t delta) valid rfl (readAt i).1 (readAt i).2.2
    limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide)
    claim (fault_valid true) staff_link (by rfl) staff_valid (by unfold balancedBefore; decide)
    (saleDocuments i).1 (saleDocuments i).2.1 (finish_ok true true true true seq) check2 rfl rfl
    (counter_open t mode valid) repairOK invoice_link path_ok attempt_ok (saleDocuments i).2.2
    ((BookBankGap.test_exact BookBankGap.actual delta.val sarbash).mpr
      ((BookBankGap.actual_range delta.val).mpr delta.property))
    rfl (readAt i).2.1 bank court (fun _ h => amt.trans h)

end Obligations.Audit.BookFill.ChargeTests
