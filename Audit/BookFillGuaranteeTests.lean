import Audit.BookFillGuaranteeJoint
namespace Obligations.Audit.BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => guarantee String
local notation "P" => snd2.suspension.get (by rfl)
local notation "H" => guaranteeSource (L over) "кандидат" snd2.review P

def complete44 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (guarantee String)) (n : Nat) :=
  joint44 limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) Tests.tail report y answers n

theorem complete44_exact (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (guarantee String)) (n : Nat) :
    complete44 delta report y answers n ↔ n = 0 ∧ report = observed enteredIV ∧
      BookBankGap.possible BookBankGap.actual (some delta) sarbash y ∧
      Block.solved ⟨none,.prohibited⟩ sarbash G H answers := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete44
  rw [joint44_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" award2 snd2.review P 50 none (by decide) (by intro _ h; contradiction)
    (some delta) Tests.tail report y answers
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok registeredIV allowed,
    and_iff_right matching.2]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega

theorem actual44 :
    ∃ tr : Block.answer G .assign, tr ≠ .ok .transferred ∧
    ∀ report y answers n, complete44 17 report y answers n ↔
      n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) ∧
        answers = gValues (L over) tr := by
  obtain ⟨legal,tr,blocked,computed⟩ := guarantee_read (L over) "кандидат" rates award2 snd2.review P
    ⟨none,.prohibited⟩ sarbash check2 rfl rfl
  refine ⟨tr,blocked,?_⟩
  intro report y answers n
  rw [complete44_exact,BookBankGap.actual_read]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h => Block.unique _ _ _ _ legal _ _ h computed,fun e => e.symm ▸ computed⟩))

theorem range44 (delta : Int) :
    (∃ y answers, complete44 delta (observed enteredIV) y answers 0) ↔ 0 ≤ delta ∧ delta ≤ 30 := by
  have criterion := (bankOK_exact BookBankGap.actual (some delta) sarbash).symm.trans
    ((BookBankGap.test_exact _ delta sarbash).trans (BookBankGap.actual_range delta))
  rw [← criterion]
  constructor
  · rintro ⟨y,answers,h⟩
    exact ⟨y,((complete44_exact ..).mp h).2.2.1⟩
  rintro ⟨y,h⟩
  obtain ⟨_,tr,_,computed⟩ := guarantee_read (L over) "кандидат" rates award2 snd2.review P
    ⟨none,.prohibited⟩ sarbash check2 rfl rfl
  exact ⟨y,_,(complete44_exact ..).mpr ⟨rfl,rfl,h,computed⟩⟩

end Obligations.Audit.BookFill.ChargeTests
