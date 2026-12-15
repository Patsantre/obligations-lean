import Audit.BookOrderRivalBuild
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
theorem certified_risk (same first : Bool) (other : Nat) (seq : Sequence)
    (mode : t = pending ∨ t = tiny ∨ t = policy) (valid : BookSanctions.valid Q)
    (pen : Option Nat) (allowed : BookSanctions.allowed Q pen) :
    Identity.query ((certifiedCase t delta same first other seq mode valid).trial.compile pen allowed).book
      [] (titleRoot .risk) =
        OrderAudit.Timeline.Rival.riskQuestion ⟨limited,sliceAt same first,provedIV,5,endDate,enteredIV⟩ := by
  have court : courtAt (eventFile t delta same first) (courtId Q) = some Q := by simp [courtAt,eventFile,unique]
  have amt : amountAt (eventFile t delta same first) (bankId bankEntry) = some delta.val := rfl
  have bank : Events.bankAt (eventFile t delta same first) (bankId bankEntry) = some bankEntry := by
    simp [Events.bankAt,eventFile,unique]
  have claim : sameClaim limited Q (reportAt same).base := by
    exact limited_run.2.2.2.2.1
  exact issueFrom_risk limited Q ⟨none,.prohibited⟩ 1500 other c 1500 (receipts same) endDate 8
    (reportAt same) 40 staff (evidence true) none ordinary provedIV (fun _ => first) (preDue same first) enteredIV (dueAccount same first)
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta.val) invoice true 50 continued j groupCase repair returned (atCounter t)
    (finish true true true true seq) (eventFile t delta same first) valid rfl (derive same first).1
    limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide)
    claim (fault_valid true) staff_link (by rfl) staff_valid (by unfold balancedBefore; decide)
    (derive same first).2.1 (derive same first).2.2.1 (finish_ok true true true true seq) check2 rfl rfl
    (counter_open t mode valid) repairOK invoice_link path_ok attempt_ok (derive same first).2.2.2
    ((BookBankGap.test_exact BookBankGap.actual delta.val sarbash).mpr
      ((BookBankGap.actual_range delta.val).mpr delta.property))
    rfl (entryAt t delta same first) bank court (fun _ h => amt.trans h) pen allowed
end Obligations.Audit.BookFill.ChargeTests
