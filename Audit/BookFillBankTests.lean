import Audit.BookFillBankJoint
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy
open ClaimTransfer Formality

def complete34 (g : DealFacts String String) (bank : BookBankGap.Case) (gap : Option Int)
    (report : Report32) (y : BookBankGap.Field → Int) (n : Nat) :=
  joint34 limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV g paidIV bank gap Tests.tail report y n

theorem complete34_exact (g : DealFacts String String)
    (valid : TitleOK limited splitSale provedIV endDate g paidIV)
    (matched : sameDocument limited splitSale provedIV endDate g)
    (bank : BookBankGap.Case) (gap : Option Int)
    (report : Report32) (y : BookBankGap.Field → Int) (n : Nat) :
    complete34 g bank gap report y n ↔ n = 0 ∧ report = observed g ∧ BookBankGap.possible bank gap sarbash y := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete34
  rw [joint34_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV g paidIV bank gap Tests.tail report y
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok valid allowed,
    and_iff_right matched]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega


theorem combined_range (bank : BookBankGap.Case) (gap : Option Int) :
    (∃ y, complete34 caseIV bank gap (observed caseIV) y 0) ↔ bankOK bank gap = true := by
  rw [bankOK_exact _ _ sarbash]
  exact exists_congr fun y => (complete34_exact _ basicIV matching.1 bank gap _ y 0).trans
    (by simp)

theorem combined_intervals (delta : Int) :
    (∃ y, complete34 caseIV BookBankGap.unresolved (some delta) (observed caseIV) y 0) ↔
      (-11 ≤ delta ∧ delta ≤ -8) ∨ (-3 ≤ delta ∧ delta ≤ 0) :=
  (combined_range ..).trans ((BookBankGap.test_exact _ delta sarbash).trans
    (BookBankGap.two_intervals delta))

theorem combined_actual (report : Report32) (y : BookBankGap.Field → Int) (n : Nat) :
    complete34 enteredIV BookBankGap.actual (some 17) report y n ↔
      n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) := by
  rw [complete34_exact _ registeredIV matching.2,BookBankGap.actual_read]

theorem combined_conflict (report : Report32) (y : BookBankGap.Field → Int) (n : Nat) :
    ¬ complete34 caseIV BookBankGap.unresolved (some (-6)) report y n := by
  intro h
  obtain ⟨rfl,rfl,_⟩ := (complete34_exact _ basicIV matching.1 _ _ _ _ _).mp h
  have bad := (combined_intervals (-6)).mp ⟨y,h⟩
  omega

end Obligations.Audit.BookFill.ChargeTests
