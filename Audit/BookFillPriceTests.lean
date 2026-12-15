import Audit.BookFillBlockJoint
import Audit.BookCashDepositTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
local notation "G" => securityBlock String
local notation "P" => snd2.suspension.get (by rfl)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def invoice : BookDeposit.Ledger String :=
  ⟨"наследник","фонд","поставка",410,⟨8,0⟩,BookCashDepositTests.testPlan⟩

theorem invoice_link : linkedPrice (L over) invoice :=
  ⟨rfl,rfl,rfl,by decide,by rfl,rfl⟩

local notation "H" => combineSource (guarantee String) (priceBlock String) (distinctPrice String)
  (guaranteeSource (L over) "кандидат" snd2.review P) (priceSource invoice true 50)

def complete49 (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (securityBlock String)) (n : Nat) :=
  jointBlock limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) G H Tests.tail report y answers n

theorem complete49_exact (delta : Int) (report : Report32) (y : BookBankGap.Field → Int)
    (answers : Block.values (securityBlock String)) (n : Nat) :
    complete49 delta report y answers n ↔ n = 0 ∧ report = observed enteredIV ∧
      BookBankGap.possible BookBankGap.actual (some delta) sarbash y ∧
      Block.solved ⟨none,.prohibited⟩ sarbash G H answers := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete49
  rw [jointBlock_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    BookBankGap.actual (some delta) G H Tests.tail report y answers
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok registeredIV allowed,
    and_iff_right matching.2]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega

theorem actual49 :
    ∃ answers : Block.values G, balancedPrice (L over) invoice (fun i => answers (Sum.inr i)) ∧
      ∀ report y other n, complete49 17 report y other n ↔
        n = 0 ∧ report = observed enteredIV ∧ y = BookBankGap.sheet ⟨17,33,0⟩ (0,0) ∧
          other = answers := by
  obtain ⟨a1,tr,_,h1⟩ := guarantee_read (L over) "кандидат" rates award2 snd2.review P
    ⟨none,.prohibited⟩ sarbash check2 rfl rfl
  obtain ⟨base,h2,_⟩ := price_reading (L over) invoice true 50 ⟨none,.prohibited⟩ sarbash invoice_link
  have a2 := price_valid (L over) invoice true 50 ⟨none,.prohibited⟩ sarbash invoice_link
  have legal : Block.valid ⟨none,.prohibited⟩ sarbash G H := (combined_valid ..).mpr ⟨a1,a2⟩
  let values := combineValues (guarantee String) (priceBlock String) (distinctPrice String)
    (gValues (L over) tr) (priceAnswers invoice true 50 base)
  have computed : Block.solved ⟨none,.prohibited⟩ sarbash G H values := (combined_solved ..).mpr ⟨h1,h2⟩
  refine ⟨values,price_balance (L over) invoice true 50 _ _ invoice_link _ h2,?_⟩
  intro report y other n
  rw [complete49_exact,BookBankGap.actual_read]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h => Block.unique _ _ _ _ legal _ _ h computed,fun e => e.symm ▸ computed⟩))

theorem invoice_checks :
    BookDeposit.ledgerView invoice = some ⟨90,0,290,290⟩ ∧
    BookDeposit.requested invoice.plan.instructions 0 = 110 ∧
    ¬ linkedPrice (L over) {invoice with price := 380} ∧
    ¬ linkedPrice (L over) {invoice with plan := {invoice.plan with instructions := [("один",40),("один",70)]}} := by
  refine ⟨rfl,rfl,fun h => ?_,fun h => ?_⟩
  · exact (show (260 : Nat) ≠ 290 by decide) h.2.2.2.2.2
  · have eq : (none : Option BookDeposit.Totals) = some _ := h.2.2.2.2.1
    cases eq

end Obligations.Audit.BookFill.ChargeTests
