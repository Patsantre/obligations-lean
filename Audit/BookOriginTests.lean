import Audit.BookOriginLedger
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


open Origin Identity Documents
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq

abbrev Observed := {d : Int // 0 ≤ d ∧ d ≤ 30}

noncomputable def sourced (delta : Observed) : Source String sarbash :=
  Origin.build limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta.val) invoice true 50 continued j groupCase repair returned counter F
    checked limited_run.1 limited_run.2.1 limited_run.2.2.1 (by decide) (by rw [limited_run.2.2.2.2.2.1]; decide) limited_run.2.2.2.2.1 (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link repairOK invoice_link path_ok attempt_ok
    matching.2 ((BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl)
    ((BookBankGap.test_exact BookBankGap.actual delta.val sarbash).mpr
      ((BookBankGap.actual_range delta.val).mpr delta.property))

variable {I : Type} (amounts : I → Observed)
local notation "B" => sourced part objected intact yes seq
local notation "S" => fun i => B (amounts i)

def reports := JointlyRealizable (together105 (books (S)) (ties (S)))

theorem reports_exact :
    reports part objected intact yes seq amounts ↔ ∀ i j, amounts i = amounts j := by
  let bank : BankSource String := ⟨L over,"кандидат",rates,award2,check2,50,none,by decide,
    by intro _ h; contradiction⟩
  have main := one_file (S) limited (receive cappedOut 5 splitSale) bank (some 16)
    (fun i => (amounts i).val) (fun _ => Eq.refl limited)
    (fun _ => Eq.refl (receive cappedOut 5 splitSale)) (fun _ => Eq.refl bank)
    (fun _ => Eq.refl (some 16)) (fun i => Eq.refl (some (amounts i).val))
  exact main.trans ⟨fun h i j => Subtype.eq (h i j),fun h i j => congrArg Subtype.val (h i j)⟩

theorem repeated : reports part objected intact yes seq (fun _ : Nat => ⟨17,by decide⟩) :=
  (reports_exact ..).mpr (fun _ _ => rfl)

theorem conflict : ¬ reports part objected intact yes seq
    (fun b : Bool => if b then ⟨30,by decide⟩ else ⟨0,by decide⟩) := by
  intro h
  have eq := congrArg Subtype.val ((reports_exact ..).mp h true false)
  change (30 : Int) = 0 at eq
  contradiction

end Obligations.Audit.BookFill.ChargeTests
